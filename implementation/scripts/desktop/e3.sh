#!/usr/bin/env bash
# E3 on the desktop (WSL2, as root): certificate v2 from separated members, and dealerless
# key generation, at n = 63, malicious-with-abort. Started by e3.ps1.
#
#   e3.sh start REF [WINDOWS_DESKTOP_DIR] [DEADLINE_EPOCH]
#                     install REF into the workdir, then run the steps below in the background
#                     (resumable: run it again and finished steps are skipped). With a
#                     deadline (Unix seconds), a step that would not fit is not started, and at
#                     the deadline the run stops and the parties are ended.
#   e3.sh status      one status snapshot
#   e3.sh watch       a live dashboard (every 5 s); Ctrl+C stops the dashboard only
#   e3.sh stop        stop the run and end every party
#   e3.sh push        push the results so far to the results branch
#
# Steps, in order. The two gates are small runs of the same checks; if either fails, the
# n = 63 runs do not start, so a Linux-only problem costs minutes, not the slot.
#   install              repository at REF, MP-SPDZ (reused from the 2026-10-20 workdir when
#                        it is there), Rust, n = 3 preflight                       ~15 min
#   gate-members-v2      T1.members-v2 at n = 5 (separated members, certificate v2) ~10 min
#   gate-dealerless      T1.dealerless at n = 3                                     ~5 min
#   e3-members-v2        T1.members-v2 at S = 63 seats (21/14/14/14), the E3 claim  ~30-75 min
#   e3-dealerless        T1.dealerless at n = 63                                    ~10-20 min
#   package              whitelisted results, secret scan, SHA256SUMS, tarball, push
#
# Safeguards, so a crash or a stall costs one try, not the run:
#   - tries: 2 for install and each gate, 3 for each n = 63 step; a failed try's directory
#     is kept (<name>.failed-<time>) and pushed with the rest;
#   - a time cap per try (90/30/20/150/60 min), and the hard stop (e3.ps1 -Hours);
#   - a stall watchdog: under 120 CPU-seconds on the whole machine and no file change for
#     20 min ends the try's parties, and the next try starts;
#   - between tries and on a resume, every party left behind is ended;
#   - results are pushed after every step, every hour and at the end, and copied to the
#     Windows Desktop every 5 minutes; a resume (the same command again) skips finished steps.
#
# Every party records its CPU time (user + system) in the reports' measurements. Status
# snapshots go to $W/status-cache/ and to the Windows Desktop (latagg-e3-<date>). Member
# state directories (TLS keys, key shares) never leave $W.
set -uo pipefail

DATE=2026-11-03
W=${LATAGG_E3_WORKDIR:-/root/latagg-e3-$DATE}
OLD_MPSPDZ=${LATAGG_E3_OLD_MPSPDZ:-/root/latagg-night-2026-10-20/mp-spdz}
REPO_SLUG=exocognosis/lattice-aggregation
BRANCH=results/andrew-desktop-$DATE
LOG=$W/e3.log
STATE=$W/state
CACHE=$W/status-cache
RES=$W/results
REPO=$W/lattice-aggregation
# Party processes, by command line (pkill -x sees only the first 15 characters of a name,
# so it never matches malicious-atlas-party.x). Parties start as ./<binary>, under time -v.
PARTY_RE='^(/usr/bin/time -v )?\./(malicious-)?atlas-party'

mkdir -p "$W" "$STATE" "$CACHE" "$RES"
[ -f "$HOME/.cargo/env" ] && . "$HOME/.cargo/env"

say() { printf '\n[%s] === %s\n' "$(date '+%F %T')" "$*"; }

win_dir() {
    local d
    if [ -s "$STATE/windesk" ] && [ -d "$(cat "$STATE/windesk")" ]; then
        echo "$(cat "$STATE/windesk")/latagg-e3-$DATE"
        return
    fi
    d=$(ls -d /mnt/c/Users/*/Desktop /mnt/c/Users/*/OneDrive*/Desktop 2>/dev/null \
        | grep -viE '/(Public|Default|All Users)/' | head -1)
    [ -n "$d" ] && echo "$d/latagg-e3-$DATE" || echo "$W/windows-copy"
}

left_min() {  # minutes until the deadline (a large number without one)
    if [ -s "$STATE/deadline" ]; then
        echo $(( ($(cat "$STATE/deadline") - $(date +%s)) / 60 ))
    else
        echo 1000000
    fi
}

step() {  # step NAME EST_MIN TRIES CAP_MIN DESCRIPTION COMMAND...
    # Up to TRIES tries, each ended after CAP_MIN minutes (or sooner by the stall watchdog);
    # parties left by a try are ended before the next one. A try is started only if EST_MIN
    # fits before the deadline. A finished step is skipped on resume. After the step, pass or
    # fail, the results so far are pushed, so a crash later loses nothing already measured.
    local name=$1 est=$2 tries=$3 cap=$4 desc=$5; shift 5
    if [ -e "$STATE/$name.done" ]; then
        say "step $name already done: $desc"
        return 0
    fi
    local try rc=1
    for try in $(seq 1 "$tries"); do
        if [ "$(left_min)" -lt "$est" ]; then
            say "step $name try $try NOT STARTED: needs about $est min, $(left_min) min left before the deadline ($desc)"
            echo "$(date '+%F %T') step $name try $try not started: deadline" >> "$STATE/steps.txt"
            break
        fi
        say "step $name, try $try of $tries (cap $cap min): $desc"
        echo "$name (try $try of $tries): $desc" > "$STATE/current"
        echo "$name" > "$STATE/current.name"
        date +%s > "$STATE/current.started"
        # timeout leads its own process group: the watchdog and stop end the try through it
        timeout --signal=TERM --kill-after=120 "$((cap * 60))" "$@" &
        echo $! > "$STATE/try.pid"
        wait $!
        rc=$?
        rm -f "$STATE/try.pid"
        local why=""
        [ $rc -eq 124 ] && why=", stopped at the $cap min cap"
        [ -e "$STATE/stalled" ] && why=", ended by the stall watchdog: $(cat "$STATE/stalled")"
        echo "$(date '+%F %T') step $name try $try exit $rc ($(( ($(date +%s) - $(cat "$STATE/current.started")) / 60 )) min$why)" >> "$STATE/steps.txt"
        rm -f "$STATE/stalled"
        end_parties >/dev/null  # nothing from this try may linger into the next one
        [ $rc -eq 0 ] && break
        [ -e "$STATE/STOPPING" ] && break
    done
    rm -f "$STATE/current" "$STATE/current.name" "$STATE/current.started"
    [ $rc -eq 0 ] && touch "$STATE/$name.done"
    push_results >> "$CACHE/push.log" 2>&1
    return $rc
}

acceptance() {  # acceptance NAME ARGS...: one acceptance run into results/NAME (a failed try is kept aside)
    local name=$1; shift
    local out=$RES/$name
    if [ -d "$out" ]; then
        mv "$out" "$out.failed-$(date +%Y%m%dT%H%M%S)"
    fi
    mkdir -p "$out"
    ulimit -n "$(ulimit -Hn)" 2>/dev/null || true
    ulimit -u "$(ulimit -Hu)" 2>/dev/null || true
    (cd "$REPO" && python3 scripts/product/acceptance.py --mpspdz "$W/mp-spdz" --quick --out "$out" "$@" \
        </dev/null 2>&1 | tee "$out/console.log")
    # acceptance.py exits 1 if any check that ran failed; the pipe hides that, the report does not
    python3 - "$out/report.json" <<'PY'
import json, sys
try:
    checks = json.load(open(sys.argv[1]))["checks"]
except (OSError, ValueError, KeyError):
    sys.exit(1)
ran = [c for c in checks if c["status"] != "NOT RUN"]
sys.exit(0 if ran and all(c["status"] == "PASS" for c in ran) else 1)
PY
}

install_step() {
    local ref=$1
    # Reuse the 2026-10-20 MP-SPDZ build (same pinned commit; the overlay has not changed
    # since). install.sh copies only overlay files that differ, so make finds it up to date.
    # Only the build is copied: that night's key shares (Persistence), TLS keys (Player-Data)
    # and compiled programs stay behind, so this run makes its own, as a fresh build would.
    # Without the old workdir, install.sh builds MP-SPDZ from scratch (about an hour).
    if [ ! -d "$W/mp-spdz" ] && [ -x "$OLD_MPSPDZ/malicious-atlas-party.x" ]; then
        say "copying the 2026-10-20 MP-SPDZ build from $OLD_MPSPDZ (without its keys, data and programs)"
        mkdir -p "$W/mp-spdz"
        if tar -C "$OLD_MPSPDZ" --exclude=./Persistence --exclude=./Player-Data \
                --exclude=./Programs/Bytecode --exclude=./Programs/Schedules -cf - . \
                | tar -C "$W/mp-spdz" -xpf -; then
            mkdir -p "$W/mp-spdz/Persistence" "$W/mp-spdz/Player-Data" \
                "$W/mp-spdz/Programs/Bytecode" "$W/mp-spdz/Programs/Schedules"
        else
            rm -rf "$W/mp-spdz"; say "copy failed; install.sh will build MP-SPDZ"
        fi
    fi
    if [ -n "${LATAGG_E3_LOCAL_REPO:-}" ]; then  # testing: install from a local checkout
        bash "$LATAGG_E3_LOCAL_REPO/scripts/desktop/install.sh" --ref "$ref" --workdir "$W" \
            --from-local "$LATAGG_E3_LOCAL_REPO" --no-sweep --no-churn --yes
    else
        gh api -H 'Accept: application/vnd.github.raw' \
            "repos/$REPO_SLUG/contents/scripts/desktop/install.sh?ref=$ref" \
            | bash -s -- --ref "$ref" --workdir "$W" --no-sweep --no-churn --yes
    fi
    local rc=$?
    [ $rc -eq 0 ] || return $rc
    [ "$(git -C "$REPO" rev-parse HEAD)" = "$ref" ] || { say "checkout is not at $ref"; return 1; }
    host_info
}

host_info() {  # the facts a reader of the results needs about this machine
    {
        echo "date: $(date -Is)"
        echo "commit: $(git -C "$REPO" rev-parse HEAD)"
        echo "kernel: $(uname -r)"
        grep -m1 'model name' /proc/cpuinfo
        echo "cores: $(nproc)"
        free -g | awk '/Mem/{print "memory: " $2 " GB"}'
        echo "ip_local_port_range: $(cat /proc/sys/net/ipv4/ip_local_port_range)"
        echo "ulimit -n: $(ulimit -Hn), ulimit -u: $(ulimit -Hu)"
        echo "rustc: $(cd "$REPO" && rustc --version 2>&1)"
        echo "python: $(python3 --version 2>&1)"
        echo "mp-spdz: $(git -C "$W/mp-spdz" rev-parse HEAD 2>/dev/null)"
    } > "$RES/host.txt"
    cat "$RES/host.txt"
    local low
    low=$(awk '{print $1}' /proc/sys/net/ipv4/ip_local_port_range)
    [ "$low" -gt 29200 ] || say "WARNING: ephemeral ports start at $low, inside the MPC ports (14000-29200)"
}

snapshot() {  # snapshot FILE: a status report in markdown
    {
        echo "# E3 run status, $(date '+%F %T')"
        echo
        echo "- step: $(cat "$STATE/current" 2>/dev/null || echo none)"
        if [ -e "$STATE/current.started" ]; then
            echo "- step running for: $(( ($(date +%s) - $(cat "$STATE/current.started")) / 60 )) min"
        fi
        echo "- runner: $( { [ -s "$STATE/runner.pid" ] && kill -0 "$(cat "$STATE/runner.pid")" 2>/dev/null && echo running; } || \
            { [ -e "$STATE/DONE" ] && echo finished; } || echo stopped)"
        [ -s "$STATE/deadline" ] && echo "- deadline: $(date -d "@$(cat "$STATE/deadline")" '+%a %H:%M') ($(left_min) min left)"
        echo "- load: $(cut -d' ' -f1-3 /proc/loadavg); memory used: $(free -g | awk '/Mem/{print $3 " of " $2}') GB"
        echo "- parties alive: $(pgrep -c -f '^\./(malicious-)?atlas-party' || true)"
        echo "- steps finished: $(ls "$STATE"/*.done 2>/dev/null | xargs -n1 basename 2>/dev/null | sed 's/.done//' | tr '\n' ' ')"
        echo
        echo "## Steps"
        echo
        cat "$STATE/steps.txt" 2>/dev/null || echo "none finished yet"
        local d
        for d in "$RES"/*/; do
            [ -f "$d/report.md" ] || continue
            echo
            echo "## $(basename "$d")"
            echo
            grep -E '^\| `T|^\*\*Result' "$d/report.md" | grep -v 'NOT RUN'
        done
        local svc
        svc=$(ls -t "$RES"/*/logs/*-service.log 2>/dev/null | head -1)
        if [ -n "$svc" ]; then
            echo
            echo "## Last lines of $(basename "$svc")"
            echo
            tail -5 "$svc" | cut -c1-160
        fi
    } > "$1"
}

package() {  # package DIR: whitelisted results, secret scan, checksums
    local dst=$1 d name
    rm -rf "$dst"; mkdir -p "$dst"
    cp "$RES/host.txt" "$LOG" "$STATE/steps.txt" "$CACHE/latest.md" "$dst/" 2>/dev/null
    cp "$W/install.log" "$CACHE/watchdog-events.txt" "$dst/" 2>/dev/null
    mkdir -p "$dst/preflight"  # install.sh's n = 3 preflight (byte-identical to FIPS 204)
    cp "$RES"/preflight.jsonl "$RES"/host.json "$RES"/limits.json "$dst/preflight/" 2>/dev/null
    for d in "$RES"/*/; do
        # every try, including one killed before it wrote its report: its logs say why
        [ -f "$d/report.json" ] || [ -d "$d/logs" ] || [ -f "$d/console.log" ] || continue
        name=$(basename "$d")
        mkdir -p "$dst/$name/logs"
        cp "$d"/report.json "$d"/report.md "$d"/console.log "$dst/$name/" 2>/dev/null
        cp "$d"/*.cert "$d"/*.checkpoint.json "$d"/dealerless.json "$dst/$name/" 2>/dev/null
        cp "$d"/logs/*.log "$dst/$name/logs/" 2>/dev/null
        if [ -d "$d/members-v2" ]; then
            mkdir -p "$dst/$name/members-v2/svc-out"
            cp "$d"/members-v2/report.json "$d"/members-v2/validator-set.json "$d"/members-v2/members.json \
                "$d"/members-v2/member-*.json "$d"/members-v2/opening-*.json "$dst/$name/members-v2/" 2>/dev/null
            cp "$d"/members-v2/svc/out/* "$dst/$name/members-v2/svc-out/" 2>/dev/null
        fi
    done
    # Secret scan: nothing key-like goes out. A hit is removed and listed in the README.
    local hits
    hits=$(cd "$dst" && { grep -rlE 'PRIVATE KEY|BEGIN (RSA|EC|ENCRYPTED)' . ;
                          find . \( -name '*.key' -o -name '*.pem' -o -name 'seeds.json' \
                                    -o -path '*Persistence*' -o -path '*Player-Data*' \) -print ; } | sort -u)
    if [ -n "$hits" ]; then
        echo "$hits" > "$W/removed-by-secret-scan.txt"
        (cd "$dst" && echo "$hits" | xargs -r rm -f)
    fi
    (cd "$dst" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS)
    cat > "$dst/README.md" <<EOF
# E3 desktop run, $DATE

Certificate v2 from separated members and dealerless key generation at n = 63,
malicious-with-abort, on the collaborator's desktop (Threadripper PRO 5975WX, WSL2).
Commit $(cat "$STATE/ref" 2>/dev/null). Every party's CPU time is in the measurements
(cpu_s_parties, cpu_s_party_mean, cpu_s_party_max, cpu_s_total).
Internal, unreviewed.
Packaged $(date '+%F %T'); $(cat "$STATE/current" 2>/dev/null || echo "no step running").
Files removed by the secret scan: $( [ -n "$hits" ] && echo "$hits" | tr '\n' ' ' || echo none).
EOF
}

push_results() {
    local work=/root/latagg-e3-push
    rm -rf "$work"; mkdir -p "$work"
    package "$work/results/andrew-desktop-$DATE"
    if [ -e "$STATE/DONE" ]; then
        tar -czf "$W/e3-results-$DATE.tar.gz" -C "$work/results" "andrew-desktop-$DATE"
        sha256sum "$W/e3-results-$DATE.tar.gz" | tee "$W/e3-results-$DATE.tar.gz.sha256"
    fi
    if [ -n "${LATAGG_E3_NO_PUSH:-}" ]; then
        echo "$(date '+%F %T') push skipped (LATAGG_E3_NO_PUSH)"
        return 0
    fi
    cd "$work" || return 1
    git init -q -b "$BRANCH"
    git config user.name "Rick Glenn"
    git config user.email "${LATAGG_GIT_EMAIL:?set LATAGG_GIT_EMAIL}"
    git add -A
    git commit -q -m "E3 desktop run $DATE: results as of $(date '+%F %T')

Internal, unreviewed."
    gh auth setup-git >/dev/null 2>&1 || true
    if git push -q -f "https://github.com/$REPO_SLUG.git" "HEAD:refs/heads/$BRANCH" 2>"$work/push.err"; then
        echo "$(date '+%F %T') pushed results to $BRANCH"
    else
        echo "$(date '+%F %T') push failed: $(tail -1 "$work/push.err")"
    fi
    cd / || true
}

end_parties() {  # end every MPC process this run may have started
    pkill -TERM -f 'scripts/product/acceptance.py' 2>/dev/null
    pkill -TERM -f 'scripts/committee_signing/(run_committee_signing|member|members)\.py' 2>/dev/null
    pkill -TERM -f "$PARTY_RE" 2>/dev/null
    sleep 10
    pkill -KILL -f "$PARTY_RE" 2>/dev/null
    pkill -KILL -f 'scripts/committee_signing/(run_committee_signing|member|members)\.py' 2>/dev/null
    echo "parties still alive: $(pgrep -c -f '^\./(malicious-)?atlas-party' || true)"
}

end_try() {  # end the step try in progress (its timeout's process group), then every party
    local pid
    pid=$(cat "$STATE/try.pid" 2>/dev/null)
    [ -n "$pid" ] && kill -TERM -- "-$pid" 2>/dev/null
    end_parties
}

stop_runner() {
    local pid
    touch "$STATE/STOPPING"  # no further tries
    [ -s "$STATE/current" ] && echo "$(date '+%F %T') stopped during $(cut -d: -f1 "$STATE/current"); a resume reruns this step" >> "$STATE/steps.txt"
    pid=$(cat "$STATE/runner.pid" 2>/dev/null)
    if [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; then
        kill -TERM -- "-$pid" 2>/dev/null || kill -TERM "$pid"
        echo "runner stopped (pid $pid)"
    else
        echo "no runner running"
    fi
    end_try
    echo "parties ended; a resume reruns the step that was going"
}

cpu_busy_s() {  # CPU-seconds the whole machine (the WSL VM) has spent busy since boot
    awk '/^cpu /{print int(($2 + $3 + $4 + $7 + $8 + $9) / 100)}' /proc/stat
}

stall_check() {  # the stall watchdog, once per monitor tick
    # A try is stalled when, for STALL_MIN minutes, the machine has done almost nothing
    # (under STALL_CPU_S CPU-seconds in all) and no result or log file has changed: parties
    # waiting on a peer that died, or a hung phase. Its parties are ended, the try fails, and
    # the step's next try starts. A healthy n = 63 run burns thousands of CPU-seconds a minute.
    local stall_min=${LATAGG_E3_STALL_MIN:-20} stall_cpu=${LATAGG_E3_STALL_CPU_S:-120}
    local now busy started
    [ -e "$STATE/try.pid" ] && [ -s "$STATE/current.started" ] || { rm -f "$STATE/cpu.samples"; return; }
    now=$(date +%s); busy=$(cpu_busy_s); started=$(cat "$STATE/current.started")
    echo "$now $busy $started" >> "$STATE/cpu.samples"
    # the newest sample of this try that is at least stall_min old
    local then_busy
    then_busy=$(awk -v s="$started" -v t=$((now - stall_min * 60)) '$3 == s && $1 <= t {b = $2} END {print b}' "$STATE/cpu.samples")
    [ -n "$then_busy" ] || return
    tail -200 "$STATE/cpu.samples" > "$STATE/cpu.samples.new" && mv "$STATE/cpu.samples.new" "$STATE/cpu.samples"
    [ $((busy - then_busy)) -lt "$stall_cpu" ] || return
    [ -z "$(find "$RES" "$W/install.log" -mmin "-$stall_min" -type f -print -quit 2>/dev/null)" ] || return
    echo "$((busy - then_busy)) CPU-seconds and no file change in $stall_min min" > "$STATE/stalled"
    echo "$(date '+%F %T') STALL in $(cat "$STATE/current" 2>/dev/null): $(cat "$STATE/stalled"); ending the try" \
        | tee -a "$LOG" "$CACHE/watchdog-events.txt"
    end_try >> "$LOG" 2>&1
}

monitor() {  # status cache every 5 min, copy to Windows, hourly push, deadline
    local out tick=0
    out=$(win_dir); mkdir -p "$out"
    echo $$ > "$STATE/monitor.pid"
    echo "monitor started $(date '+%F %T'); cache $CACHE; Windows copy $out"
    sleep 5
    while [ -e "$STATE/RUNNING" ]; do
        if [ -s "$STATE/deadline" ] && [ "$(date +%s)" -ge "$(cat "$STATE/deadline")" ]; then
            echo "$(date '+%F %T') DEADLINE reached; stopping the run" | tee -a "$LOG"
            stop_runner >> "$LOG" 2>&1
            sleep 5
            break
        fi
        stall_check
        if [ $((tick % 10)) -eq 0 ]; then  # every 5 minutes
            snapshot "$CACHE/latest.md"
            cp "$CACHE/latest.md" "$CACHE/$(date +%Y%m%dT%H%M%S).md"
            mkdir -p "$out"
            cp "$CACHE/latest.md" "$LOG" "$out/" 2>/dev/null
        fi
        if [ $((tick % 120)) -eq 119 ]; then  # every hour
            push_results >> "$CACHE/push.log" 2>&1
        fi
        tick=$((tick + 1))
        sleep "${LATAGG_E3_TICK_S:-30}"
    done
    rm -f "$STATE/RUNNING"
    snapshot "$CACHE/latest.md"
    push_results >> "$CACHE/push.log" 2>&1
    tail -2 "$CACHE/push.log" >> "$LOG"
    mkdir -p "$out"
    cp "$CACHE/latest.md" "$LOG" "$out/" 2>/dev/null
    package "$out/results" 2>/dev/null
    cp "$W"/e3-results-*.tar.gz* "$out/" 2>/dev/null
    rm -f "$STATE/monitor.pid"
    echo "monitor stopped $(date '+%F %T')"
}

run() {  # the steps; started in the background (own session) by `start`
    local ref=$1
    rm -f "$STATE/DONE"
    echo $$ > "$STATE/runner.pid"
    touch "$STATE/RUNNING"
    trap 'rm -f "$STATE/RUNNING" "$STATE/runner.pid"; say "runner stopped"' EXIT
    setsid bash "$W/e3.sh" monitor >> "$CACHE/monitor.log" 2>&1 < /dev/null &
    say "E3 run starting at $ref in $W"
    [ -s "$STATE/deadline" ] && say "deadline: $(date -d "@$(cat "$STATE/deadline")" '+%F %T') ($(left_min) min from now)"

    if [ -n "${LATAGG_E3_SELFTEST:-}" ]; then  # testing the safeguards: a hung try, then a capped one
        step selftest-stall 0 2 30 "a party that never makes progress (the watchdog ends it)" \
            bash -c 'exec -a ./malicious-atlas-party.x sleep 100000'
        step selftest-cap 0 1 1 "a busy try longer than its 1 min cap (busy, so not a stall)" \
            bash -c 'exec -a ./atlas-party.x bash -c "while :; do :; done"'
        touch "$STATE/DONE"; say "selftest finished"; return 0
    fi
    local A=(bash "$W/e3.sh" acceptance)
    #    name            est tries cap  description
    step install         15  2     90   "install $ref into $W (MP-SPDZ, Rust, n = 3 preflight)" \
        bash "$W/e3.sh" install "$ref" \
        || { say "STOPPED: install failed or was not started. See $W/install.log"; return 1; }
    step gate-members-v2 10  2     30   "gate: T1.members-v2 at n = 5 (separated members, certificate v2)" \
        "${A[@]}" gate-members-v2-n5 --parties 3 --only T1.members-v2 --port-base 14000 \
        || { say "STOPPED: the n = 5 members-v2 gate failed; the n = 63 runs were not started. See $RES/gate-members-v2-n5"; return 1; }
    step gate-dealerless 5   2     20   "gate: T1.dealerless at n = 3" \
        "${A[@]}" gate-dealerless-n3 --parties 3 --only T1.dealerless --port-base 18500 \
        || { say "STOPPED: the n = 3 dealerless gate failed; the n = 63 runs were not started. See $RES/gate-dealerless-n3"; return 1; }
    if [ -n "${LATAGG_E3_GATES_ONLY:-}" ]; then  # testing: stop after the gates
        touch "$STATE/DONE"; say "gates passed; stopping (LATAGG_E3_GATES_ONLY)"; return 0
    fi
    step e3-members-v2   45  3     150  "E3: T1.members-v2 at S = 63 seats (21/14/14/14), malicious, dealerless key" \
        "${A[@]}" e3-members-v2-n63 --parties 63 --members-seats 63 --only T1.members-v2 --port-base 19000 \
        || say "e3-members-v2 FAILED on every try; going on to the dealerless run. See $RES/e3-members-v2-n63*"
    step e3-dealerless   15  3     60   "E3: T1.dealerless at n = 63, malicious" \
        "${A[@]}" e3-dealerless-n63 --parties 63 --only T1.dealerless --port-base 24000 \
        || say "e3-dealerless FAILED on every try. See $RES/e3-dealerless-n63*"
    touch "$STATE/DONE"
    if [ -e "$STATE/e3-members-v2.done" ] && [ -e "$STATE/e3-dealerless.done" ]; then
        say "E3 FINISHED: both n = 63 checks passed. Results: $RES and $(win_dir); branch $BRANCH (pushed by the monitor)"
    else
        say "E3 FINISHED WITH FAILURES: see $STATE/steps.txt. Results: $RES and $(win_dir); branch $BRANCH"
    fi
}

watch_loop() {
    while true; do
        local svc last
        svc=$(ls -t "$RES"/*/logs/*.log 2>/dev/null | head -1)
        last=$(tail -1 "$svc" 2>/dev/null | cut -c1-80)
        printf '%s | %-18s | %3s min | load %5s | mem %3sGB | parties %3s | %s\n' "$(date +%T)" \
            "$(cut -d: -f1 "$STATE/current" 2>/dev/null)" \
            "$( [ -e "$STATE/current.started" ] && echo $(( ($(date +%s) - $(cat "$STATE/current.started")) / 60 )) )" \
            "$(cut -d' ' -f1 /proc/loadavg)" "$(free -g | awk '/Mem/{print $3}')" \
            "$(pgrep -c -f '^\./(malicious-)?atlas-party' || true)" "$last"
        [ -e "$STATE/DONE" ] && { echo "E3 RUN FINISHED"; tail -3 "$STATE/steps.txt"; }
        sleep 5
    done
}

case "${1:-}" in
    start)
        ref=${2:?usage: e3.sh start REF [WINDOWS_DESKTOP_DIR] [DEADLINE_EPOCH]}
        if [ -s "$STATE/runner.pid" ] && kill -0 "$(cat "$STATE/runner.pid")" 2>/dev/null; then
            echo "already running (step: $(cat "$STATE/current" 2>/dev/null)); log $LOG"
            exit 0
        fi
        cp "$0" "$W/e3.sh" 2>/dev/null || true
        echo "$ref" > "$STATE/ref"
        [ -n "${3:-}" ] && echo "$3" > "$STATE/windesk"
        if [ -n "${4:-}" ]; then echo "$4" > "$STATE/deadline"; else rm -f "$STATE/deadline"; fi
        # a monitor left from a stopped run must finish before a new one starts
        while [ -s "$STATE/monitor.pid" ] && kill -0 "$(cat "$STATE/monitor.pid")" 2>/dev/null; do sleep 2; done
        # a resume after a crash: no party of the old run may still hold a port or a core
        rm -f "$STATE/STOPPING" "$STATE/stalled" "$STATE/try.pid" "$STATE/cpu.samples"
        end_parties >/dev/null
        setsid nohup bash "$W/e3.sh" run "$ref" >> "$LOG" 2>&1 < /dev/null &
        sleep 2
        echo "started (pid $!); log $LOG; status cache $CACHE"
        ;;
    run) run "${2:?}" ;;
    install) install_step "${2:?}" 2>&1 | tee -a "$W/install.log"; exit "${PIPESTATUS[0]}" ;;
    acceptance) shift; acceptance "$@" ;;
    monitor) monitor ;;
    status) snapshot /dev/stdout ;;
    watch) watch_loop ;;
    push) push_results ;;
    stop) stop_runner ;;
    *) sed -n '2,13p' "$0"; exit 2 ;;
esac
