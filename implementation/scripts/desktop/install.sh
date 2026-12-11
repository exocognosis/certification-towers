#!/usr/bin/env bash
# One-line installer for the committee-signing scaling sweep (single host).
#
#   gh api -H "Accept: application/vnd.github.raw" \
#     "repos/exocognosis/lattice-aggregation/contents/scripts/desktop/install.sh?ref=<SHA>" \
#     | LATAGG_REF=<SHA> bash
#
# (private repository: run `gh auth login && gh auth setup-git` once first;
#  if the repository is public, curl from raw.githubusercontent.com works too)
#
# or, with flags:   ... | bash -s -- --ref <SHA> --no-sweep
#
# It installs build dependencies (with sudo, for the package manager only),
# checks out this repository at <SHA>, builds MP-SPDZ at a pinned commit with
# the malicious-ATLAS overlay, builds the Rust reference verifier, checks the
# host's limits, runs an n = 3 preflight whose signatures must be
# byte-identical to FIPS 204, and then starts the sweep (scripts/desktop/sweep.py).
# It is safe to re-run: finished steps are skipped and the sweep resumes.
#
# Options (flag / environment variable):
#   --ref SHA            LATAGG_REF        repository commit to check out (required when piped)
#   --workdir DIR        LATAGG_WORKDIR    default ~/lattice-aggregation-desktop
#   --from-local DIR     LATAGG_REPO_DIR   clone from a local checkout instead of GitHub
#   --jobs N             LATAGG_JOBS       parallel build jobs (default: cores, limited by RAM)
#   --no-deps            LATAGG_NO_DEPS=1  do not install packages
#   --no-sweep           LATAGG_NO_SWEEP=1 stop after the preflight
#   --sweep-args "..."   LATAGG_SWEEP_ARGS extra sweep.py arguments, e.g. "--parties 63,127"
#   --yes                LATAGG_YES=1      do not pause before the package install
#   --binary             LATAGG_BINARY=1   binary-SHAKE256 pass (prototype): patched MP-SPDZ,
#                                          malicious-atlas-party-gf128.x, sweep --theta binary;
#                                          default workdir ~/lattice-aggregation-desktop-binary
#   --no-churn           LATAGG_NO_CHURN=1 skip the custody-tree churn demo (before the sweep)
#   --no-evidence        LATAGG_NO_EVIDENCE=1 skip the steps after the sweep: adversarial
#                                          catalogue, custody end-to-end run, evidence package
#   --check                                only report the host, missing packages and limits
set -euo pipefail

MPSPDZ_URL="https://github.com/data61/MP-SPDZ.git"
MPSPDZ_COMMIT="6a2256e327b507918859f605735543bb32a39d9d"
REPO_URL="${LATAGG_REPO_URL:-https://github.com/exocognosis/lattice-aggregation.git}"

say() { printf '\n==> %s\n' "$*"; }
info() { printf '    %s\n' "$*"; }
die() { printf '\nERROR: %s\n' "$*" >&2; exit 1; }

main() {
    local ref="${LATAGG_REF:-}" workdir="${LATAGG_WORKDIR:-}" binary="${LATAGG_BINARY:-0}"
    local from_local="${LATAGG_REPO_DIR:-}" jobs="${LATAGG_JOBS:-}" no_deps="${LATAGG_NO_DEPS:-0}"
    local no_sweep="${LATAGG_NO_SWEEP:-0}" sweep_args="${LATAGG_SWEEP_ARGS:-}" yes="${LATAGG_YES:-0}"
    local check=0 no_churn="${LATAGG_NO_CHURN:-0}" no_evidence="${LATAGG_NO_EVIDENCE:-0}"
    while [ $# -gt 0 ]; do
        case "$1" in
            --ref) ref="$2"; shift 2 ;;
            --workdir) workdir="$2"; shift 2 ;;
            --from-local) from_local="$2"; shift 2 ;;
            --jobs) jobs="$2"; shift 2 ;;
            --no-deps) no_deps=1; shift ;;
            --no-sweep) no_sweep=1; shift ;;
            --sweep-args) sweep_args="$2"; shift 2 ;;
            --yes) yes=1; shift ;;
            --check) check=1; shift ;;
            --binary) binary=1; shift ;;
            --no-churn) no_churn=1; shift ;;
            --no-evidence) no_evidence=1; shift ;;
            -h|--help) sed -n '2,36p' "${BASH_SOURCE[0]:-/dev/null}" 2>/dev/null || true; exit 0 ;;
            *) die "unknown option $1" ;;
        esac
    done
    export DEBIAN_FRONTEND=noninteractive
    # The binary pass gets its own workdir: its patched MP-SPDZ, checkout and results
    # must not touch a baseline sweep that may still be running.
    if [ -z "$workdir" ]; then
        if [ "$binary" = 1 ]; then workdir="$HOME/lattice-aggregation-desktop-binary"
        else workdir="$HOME/lattice-aggregation-desktop"; fi
    fi
    local -a theta=()
    [ "$binary" = 1 ] && theta=(--theta binary)

    # --- which commit ------------------------------------------------------------------
    if [ -z "$ref" ] && [ "$check" != 1 ]; then
        local self="${BASH_SOURCE[0]:-}"
        if [ -n "$self" ] && [ -f "$self" ] && git -C "$(dirname "$self")" rev-parse HEAD >/dev/null 2>&1; then
            ref="$(git -C "$(dirname "$self")" rev-parse HEAD)"
            [ -n "$from_local" ] || from_local="$(git -C "$(dirname "$self")" rev-parse --show-toplevel)"
            info "using this checkout's commit $ref"
        else
            die "no commit given. Pass the commit you downloaded this script from:
    gh api ... install.sh?ref=<SHA> | LATAGG_REF=<SHA> bash"
        fi
    fi

    if [[ "$ref" =~ ^[0-9a-f]{7,39}$ ]]; then
        die "give the full 40-character commit SHA, not '$ref' (git fetches a commit only by its full SHA)"
    fi

    # --- host ------------------------------------------------------------------------
    local os arch distro="" distro_like="" wsl=0 pkg=""
    os="$(uname -s)"; arch="$(uname -m)"
    case "$os" in
        Linux)
            if [ -r /etc/os-release ]; then
                # shellcheck disable=SC1091
                distro="$(. /etc/os-release; echo "${ID:-}")"
                # shellcheck disable=SC1091
                distro_like="$(. /etc/os-release; echo "${ID_LIKE:-}")"
            fi
            grep -qi microsoft /proc/version 2>/dev/null && wsl=1
            if command -v apt-get >/dev/null 2>&1; then pkg=apt
            elif command -v dnf >/dev/null 2>&1; then pkg=dnf
            fi ;;
        Darwin) pkg=brew ;;
        *) die "unsupported OS $os" ;;
    esac
    say "Host: $os $arch${distro:+ ($distro${distro_like:+, like $distro_like})}$([ "$wsl" = 1 ] && echo ', WSL2')"
    local cores mem_gb
    if [ "$os" = Linux ]; then
        cores="$(nproc)"
        mem_gb="$(awk '/MemTotal/ {printf "%d", $2/1048576}' /proc/meminfo)"
    else
        cores="$(sysctl -n hw.ncpu)"
        mem_gb="$(( $(sysctl -n hw.memsize) / 1073741824 ))"
    fi
    info "$cores cores, $mem_gb GB RAM"
    if [ "$wsl" = 1 ]; then
        info "WSL2: the VM sees only part of the machine's RAM and cores by default;"
        info "raise 'memory=' and 'processors=' in %UserProfile%\\.wslconfig for large n."
    fi

    # --- packages --------------------------------------------------------------------
    if [ "$check" = 1 ]; then
        install_packages "$pkg" "$os" "$yes" 1
        local tool
        for tool in git python3 make openssl cargo; do
            if command -v "$tool" >/dev/null 2>&1; then info "found $tool"; else info "missing $tool"; fi
        done
        if [ -x /usr/bin/time ]; then info "found /usr/bin/time"; else info "missing /usr/bin/time"; fi
        local self_dir
        self_dir="$(dirname "${BASH_SOURCE[0]:-.}")"
        if [ -f "$self_dir/sweep.py" ] && command -v python3 >/dev/null 2>&1; then
            local -a extra=()
            [ -n "$sweep_args" ] && read -r -a extra <<<"$sweep_args"
            ulimit -n "$(ulimit -Hn)" 2>/dev/null || true
            python3 "$self_dir/sweep.py" --check-limits ${theta[@]+"${theta[@]}"} ${extra[@]+"${extra[@]}"} </dev/null || true
        else
            info "limit check: run sweep.py --check-limits from a checkout"
        fi
        return 0
    fi
    if [ "$no_deps" != 1 ]; then
        install_packages "$pkg" "$os" "$yes" 0
    fi
    for tool in git python3 make openssl; do
        command -v "$tool" >/dev/null 2>&1 || die "$tool is missing"
    done
    [ -x /usr/bin/time ] || die "/usr/bin/time is missing (package 'time')"
    if ! command -v cargo >/dev/null 2>&1 && [ -f "$HOME/.cargo/env" ]; then
        # shellcheck disable=SC1091
        . "$HOME/.cargo/env"
    fi
    if ! command -v cargo >/dev/null 2>&1; then
        say "Installing Rust with rustup into ~/.cargo (no sudo)"
        command -v curl >/dev/null 2>&1 || die "curl is missing"
        local rustup_init
        rustup_init="$(mktemp)"
        curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs -o "$rustup_init"
        sh "$rustup_init" -y --profile minimal --default-toolchain none --no-modify-path </dev/null
        rm -f "$rustup_init"
        # shellcheck disable=SC1091
        . "$HOME/.cargo/env"
    fi

    # --- repository ------------------------------------------------------------------
    mkdir -p "$workdir"
    workdir="$(cd "$workdir" && pwd)"
    local repo="$workdir/lattice-aggregation" mp="$workdir/mp-spdz" results="$workdir/results"
    say "Repository at $ref in $repo"
    local src="$REPO_URL"
    [ -n "$from_local" ] && src="$(cd "$from_local" && pwd)"
    if [ ! -d "$repo/.git" ]; then
        git init -q "$repo"
    fi
    if [ "$(git -C "$repo" rev-parse HEAD 2>/dev/null || true)" != "$ref" ]; then
        GIT_TERMINAL_PROMPT=0 git -C "$repo" fetch -q --depth 1 "$src" "$ref" </dev/null \
            || die "could not fetch $ref from $src (private repository: run 'gh auth login && gh auth setup-git' first)"
        git -C "$repo" checkout -q --force --detach FETCH_HEAD
    fi
    info "checked out $(git -C "$repo" rev-parse --short HEAD)"

    # --- MP-SPDZ ---------------------------------------------------------------------
    say "MP-SPDZ $MPSPDZ_COMMIT in $mp"
    if [ ! -d "$mp/.git" ]; then
        git init -q "$mp"
    fi
    if [ "$(git -C "$mp" rev-parse HEAD 2>/dev/null || true)" != "$MPSPDZ_COMMIT" ]; then
        git -C "$mp" fetch -q --depth 1 "$MPSPDZ_URL" "$MPSPDZ_COMMIT" </dev/null \
            || die "could not fetch MP-SPDZ"
        git -C "$mp" checkout -q --force --detach FETCH_HEAD
    fi
    if [ -z "$jobs" ]; then
        # about 2 GB per compiler process
        jobs=$(( mem_gb / 2 )); [ "$jobs" -lt 1 ] && jobs=1
        [ "$jobs" -gt "$cores" ] && jobs="$cores"
    fi
    build_mpspdz "$mp" "$repo" "$os" "$jobs" "$binary"

    # --- Rust reference --------------------------------------------------------------
    say "Rust reference signer and verifier, churn demo (cargo build)"
    (cd "$repo" && cargo build -q --features raw-real-mldsa --bin committee_signing_reference \
        --bin custody_churn_demo </dev/null)
    [ -x "$repo/target/debug/committee_signing_reference" ] || die "Rust build failed"

    # --- limits ----------------------------------------------------------------------
    say "Limits"
    ulimit -n "$(ulimit -Hn)" 2>/dev/null || true
    [ "$os" = Linux ] && { ulimit -u "$(ulimit -Hu)" 2>/dev/null || true; }
    info "this session: ulimit -n $(ulimit -n), ulimit -u $(ulimit -u)"
    local sweep="$repo/scripts/desktop/sweep.py"
    local -a extra=()
    if [ -n "$sweep_args" ]; then
        read -r -a extra <<<"$sweep_args"
    fi
    python3 "$sweep" --check-limits ${theta[@]+"${theta[@]}"} ${extra[@]+"${extra[@]}"} </dev/null || true

    # --- preflight -------------------------------------------------------------------
    say "Preflight: n = 3 audit runs$([ "$binary" = 1 ] && echo ' (binary SHAKE256)'), signatures must be byte-identical to FIPS 204"
    python3 "$sweep" --mpspdz "$mp" --out "$results" --preflight ${theta[@]+"${theta[@]}"} </dev/null \
        || die "preflight failed; see $results/logs and $results/preflight.jsonl"

    # --- churn demo ------------------------------------------------------------------
    if [ "$no_churn" != 1 ]; then
        say "Churn demo: validators replaced between signing epochs (custody tree, 10,125 validators)"
        mkdir -p "$results"
        if "$repo/target/debug/custody_churn_demo" --out "$results/churn.json" </dev/null \
                | tee "$results/churn.txt"; then
            info "churn report: $results/churn.json"
        else
            info "WARNING: the churn demo failed; see $results/churn.txt (the sweep continues)"
        fi
    fi

    cat > "$workdir/resume-sweep.sh" <<EOF
#!/usr/bin/env bash
# Resumes the sweep: finished runs are skipped. Extra arguments go to sweep.py.
ulimit -n "\$(ulimit -Hn)" 2>/dev/null || true
ulimit -u "\$(ulimit -Hu)" 2>/dev/null || true
exec python3 "$sweep" --mpspdz "$mp" --out "$results" --resume ${theta[*]:-} ${sweep_args} "\$@"
EOF
    chmod +x "$workdir/resume-sweep.sh"

    if [ "$no_sweep" = 1 ]; then
        say "Done. Start or resume the sweep with: $workdir/resume-sweep.sh"
        return 0
    fi
    say "Sweep (resume any time with $workdir/resume-sweep.sh; Ctrl-C stops it)"
    info "Large n run for hours. Consider running it inside tmux or screen."
    local status=0
    python3 "$sweep" --mpspdz "$mp" --out "$results" --resume ${theta[@]+"${theta[@]}"} ${extra[@]+"${extra[@]}"} </dev/null \
        || status=$?
    [ "$no_evidence" = 1 ] && return "$status"
    collect_evidence "$repo" "$mp" "$results" "$workdir" || status=$?
    return "$status"
}

# After the sweep: the adversarial catalogue and the custody end-to-end run at n = 3, then
# the evidence package (docs/evidence/README.md). A failing step is recorded, not fatal.
collect_evidence() {
    local repo="$1" mp="$2" results="$3" workdir="$4" status=0
    say "Adversarial scenario catalogue (n = 3; builds malicious-atlas-party-test.x if needed)"
    python3 "$repo/scripts/desktop/adversarial.py" --mpspdz "$mp" --out "$results" --parties 3 \
        --build-test-machine </dev/null || { status=1; info "WARNING: some scenarios not as expected; see $results/adversarial.md"; }
    say "Custody tree -> churn -> handover -> committee signing (n = 3, 135 validators)"
    mkdir -p "$results/extra"
    python3 "$repo/scripts/committee_signing/custody_churn_run.py" --mpspdz "$mp" --parties 3 --shape 9,5,3 \
        --epochs 3 --per-epoch 2 --reuse-compiled --report "$results/extra/custody-churn-committee-n3.json" \
        </dev/null >"$results/extra/custody-churn-committee-n3.log" 2>&1 \
        || { status=1; info "WARNING: custody end-to-end failed; see $results/extra/custody-churn-committee-n3.log"; }
    tail -1 "$results/extra/custody-churn-committee-n3.log" | sed 's/^/    /'
    say "Evidence package"
    python3 "$repo/scripts/desktop/collect_evidence.py" --workdir "$workdir" --results "$results" </dev/null || status=1
    return "$status"
}

install_packages() {
    local pkg="$1" os="$2" yes="$3" check_only="${4:-0}"
    local -a sudo=()
    if [ "$os" = Linux ] && [ "$(id -u)" != 0 ]; then
        command -v sudo >/dev/null 2>&1 || die "sudo is missing; install the packages as root or pass --no-deps"
        sudo=(sudo)
    fi
    local -a pkgs=() missing=()
    case "$pkg" in
        apt)
            pkgs=(build-essential clang make cmake automake libtool git python3 curl ca-certificates time
                  openssl libssl-dev libgmp-dev libntl-dev libsodium-dev libboost-dev libboost-filesystem-dev
                  libboost-iostreams-dev libboost-thread-dev iproute2 procps)
            local p
            for p in "${pkgs[@]}"; do
                dpkg-query -W -f='${Status}' "$p" 2>/dev/null | grep -q "install ok installed" || missing+=("$p")
            done
            if [ "$check_only" = 1 ]; then report_missing apt; return 0; fi
            if [ ${#missing[@]} -gt 0 ]; then
                say "Installing packages with apt-get: ${missing[*]}"
                info "command: ${sudo[*]} apt-get update && ${sudo[*]} apt-get install -y ${missing[*]}"
                pause "$yes"
                ${sudo[@]+"${sudo[@]}"} apt-get update -qq </dev/null
                ${sudo[@]+"${sudo[@]}"} env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "${missing[@]}" </dev/null
            else
                info "all apt packages present"
            fi ;;
        dnf)
            pkgs=(gcc gcc-c++ clang make cmake automake libtool git python3 curl ca-certificates time
                  openssl openssl-devel openssl-perl gmp-devel gmp-c++ ntl-devel libsodium-devel boost-devel
                  iproute-tc procps-ng)
            local p
            for p in "${pkgs[@]}"; do
                rpm -q "$p" >/dev/null 2>&1 || missing+=("$p")
            done
            if [ "$check_only" = 1 ]; then report_missing dnf; return 0; fi
            if [ ${#missing[@]} -gt 0 ]; then
                say "Installing packages with dnf: ${missing[*]}"
                info "command: ${sudo[*]} dnf install -y ${missing[*]}"
                pause "$yes"
                ${sudo[@]+"${sudo[@]}"} dnf install -y "${missing[@]}" </dev/null
            else
                info "all dnf packages present"
            fi ;;
        brew)
            command -v brew >/dev/null 2>&1 || die "Homebrew is required on macOS: https://brew.sh"
            pkgs=(openssl@3 boost libsodium gmp ntl cmake)
            local p
            for p in "${pkgs[@]}"; do
                brew list --versions "$p" >/dev/null 2>&1 || missing+=("$p")
            done
            xcode-select -p >/dev/null 2>&1 || die "install the Xcode command line tools: xcode-select --install"
            if [ "$check_only" = 1 ]; then report_missing brew; return 0; fi
            if [ ${#missing[@]} -gt 0 ]; then
                say "Installing with Homebrew (no sudo): ${missing[*]}"
                brew install "${missing[@]}" </dev/null
            else
                info "all Homebrew packages present"
            fi ;;
        *)
            die "no supported package manager (apt-get, dnf, brew); install the dependencies yourself and pass --no-deps" ;;
    esac
}

# Uses the caller's "missing" array (bash dynamic scope).
report_missing() {
    if [ ${#missing[@]} -gt 0 ]; then
        say "$1 packages missing: ${missing[*]}"
    else
        say "all $1 packages present"
    fi
}

pause() {
    [ "$1" = 1 ] && return 0
    # stdin may be the script itself (curl | bash): read from the terminal if there is one
    if [ -r /dev/tty ] && [ -w /dev/tty ] && { : </dev/tty; } 2>/dev/null; then
        printf '    press Enter to continue, Ctrl-C to stop ' >/dev/tty
        read -r _ </dev/tty || true
    fi
}

# Adds -Wno-<flag> to CONFIG.mine only if the compiler accepts it (clang rejects
# unknown warning options under -Werror).
probe_flag() {
    local cxx="$1" flag="$2"
    echo 'int main(){}' | "$cxx" -Werror "$flag" -x c++ -fsyntax-only - >/dev/null 2>&1
}

build_mpspdz() {
    local mp="$1" repo="$2" os="$3" jobs="$4" binary="${5:-0}"
    local cxx=clang++
    command -v clang++ >/dev/null 2>&1 || cxx=g++
    # Overlay: copy only files that differ, so make does not rebuild needlessly.
    local overlay="$repo/mpc/mp-spdz-malicious-atlas" f rel
    while IFS= read -r -d '' f; do
        rel="${f#"$overlay"/}"
        mkdir -p "$mp/$(dirname "$rel")"
        cmp -s "$f" "$mp/$rel" || cp "$f" "$mp/$rel"
    done < <(find "$overlay/Protocols" "$overlay/Machines" "$overlay/GC" -type f -print0 2>/dev/null)
    # pq-tls / prng-256 apply to every build: TLS 1.3 with X25519MLKEM768 and ML-DSA-65
    # certificates, and 32-byte (ChaCha20) PRNG seeds. The others are for the binary pass:
    # the field-difference extraction matrix (hyper-invertible over GF(2^k)) and get_bit(0)
    # for GF(2^128) daBits; over Z_q the matrix entries are unchanged.
    local patch
    for patch in "$repo"/mpc/mp-spdz-patches/*.patch; do
        case "$(basename "$patch")" in
            pq-tls.patch|prng-256.patch) ;;
            *) [ "$binary" = 1 ] || continue ;;
        esac
        if git -C "$mp" apply --reverse --check "$patch" >/dev/null 2>&1; then
            info "already applied $(basename "$patch")"
            continue
        fi
        if ! git -C "$mp" apply --check "$patch" >/dev/null 2>&1; then
            # an older version of the patch is applied: restore its files first
            local -a files=()
            read -r -a files <<<"$(git -C "$mp" apply --numstat "$patch" 2>/dev/null | cut -f3 | tr '\n' ' ')"
            [ ${#files[@]} -gt 0 ] || read -r -a files <<<"$(sed -n 's#^+++ b/\([^[:space:]]*\).*#\1#p' "$patch" | tr '\n' ' ')"
            git -C "$mp" checkout -q -- "${files[@]}"
            info "restored ${files[*]}"
        fi
        git -C "$mp" apply "$patch" || die "could not apply $(basename "$patch") to MP-SPDZ"
        info "applied $(basename "$patch")"
    done
    # the post-quantum TLS patch needs OpenSSL 3.5+ (ML-KEM groups, ML-DSA certificates)
    local ossl
    ossl="$(command -v brew >/dev/null 2>&1 && echo "$(brew --prefix)/opt/openssl/bin/openssl" || echo openssl)"
    "$ossl" list -tls-groups 2>/dev/null | grep -q X25519MLKEM768 \
        || die "$ossl has no X25519MLKEM768 group: OpenSSL 3.5 or newer is needed for post-quantum TLS"
    # clang 21 needs the template disambiguator on a dependent name; valid C++ for every compiler
    if grep -q 'G\.get<' "$mp/Protocols/ReplicatedInput.hpp"; then
        sed 's/G\.get</G.template get</g' "$mp/Protocols/ReplicatedInput.hpp" > "$mp/Protocols/ReplicatedInput.hpp.new"
        mv "$mp/Protocols/ReplicatedInput.hpp.new" "$mp/Protocols/ReplicatedInput.hpp"
        info "patched Protocols/ReplicatedInput.hpp (G.template get)"
    fi
    local flags="" fl probe_cxx="$cxx"
    local -a warn=(-Wno-deprecated-literal-operator -Wno-format)
    # arm64 (Apple clang 21, and clang on Linux arm64, e.g. Docker on a Mac): sse2neon's unused
    # parameters fail -Werror (x86 never includes it)
    if [ "$os" = Darwin ] || [ "$(uname -m)" = aarch64 ] || [ "$(uname -m)" = arm64 ]; then
        warn+=(-Wno-error=unused-parameter)
    fi
    for fl in "${warn[@]}"; do
        if probe_flag "$probe_cxx" "$fl"; then flags="$flags $fl"; fi
    done
    local config
    config="# written by scripts/desktop/install.sh
CXX = $cxx
# warnings that newer compilers promote to errors under -Werror (only those this compiler knows)
BREW_CFLAGS +=$flags"
    if [ ! -f "$mp/CONFIG.mine" ] || [ "$(cat "$mp/CONFIG.mine")" != "$config" ]; then
        printf '%s\n' "$config" > "$mp/CONFIG.mine"
    fi
    info "compiler $cxx ($("$cxx" --version | head -1)), extra flags:${flags:- none}, make -j$jobs"
    local -a targets=(atlas-party.x malicious-atlas-party.x)
    [ "$binary" = 1 ] && targets+=(malicious-atlas-party-gf128.x malicious-atlas-party-binchk.x)
    say "Building ${targets[*]} (about 5-20 min the first time)"
    local log="$mp/build.log" t
    if ! make -C "$mp" -j"$jobs" "${targets[@]}" >"$log" 2>&1 </dev/null; then
        tail -40 "$log" >&2
        die "MP-SPDZ build failed; full log: $log"
    fi
    for t in "${targets[@]}"; do
        [ -x "$mp/$t" ] || die "MP-SPDZ binary $t missing"
    done
    mkdir -p "$mp/Player-Data" "$mp/Persistence" "$mp/Programs/Public-Input"
    info "built ${targets[*]}"
}

main "$@"
