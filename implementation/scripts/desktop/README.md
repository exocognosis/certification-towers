# Committee-signing scaling sweep on one desktop

This kit runs the committee-signing prototype
([docs/committee-signing-prototype.md](../../docs/committee-signing-prototype.md))
at larger committee sizes on one machine, and records what each run costs.

**What a run shows, and its limits.** A run signs one ML-DSA-65 message with
n = 63 to 511 parties.
- **Single host.** Every party runs on one machine and talks over loopback
  TCP, so wall times do not carry over to a real network.
- **Two protocols, honest majority.** Semi-honest ATLAS (`atlas-party.x`), and
  ATLAS secure with abort against a malicious minority
  (`malicious-atlas-party.x`). Committees have n = 2t + 1 parties.
- **No outside review.** This is a research prototype.

Before this kit, the prototype had been measured with up to 63 parties, on an
8-core Mac.

## Run it

Replace `<SHA>` with the full 40-character commit you are installing from.

The repository is private, so fetch the script with the GitHub CLI. Once per
machine, log in and let git use the same credentials for the clone:

```bash
gh auth login && gh auth setup-git
```

Then:

```bash
gh api -H "Accept: application/vnd.github.raw" "repos/exocognosis/lattice-aggregation/contents/scripts/desktop/install.sh?ref=<SHA>" | LATAGG_REF=<SHA> bash
```

To pass flags, use `bash -s --`:

```bash
gh api -H "Accept: application/vnd.github.raw" "repos/exocognosis/lattice-aggregation/contents/scripts/desktop/install.sh?ref=<SHA>" \
  | bash -s -- --ref <SHA> --no-sweep
```

If the repository is public, `curl -fsSL
https://raw.githubusercontent.com/exocognosis/lattice-aggregation/<SHA>/scripts/desktop/install.sh`
fetches the same file without logging in.

The script never reads answers from standard input, so piping it into `bash`
is safe. Before it installs packages, it prints the exact command. It waits
for Enter only if a terminal is attached; `--yes` skips the pause.

| Flag | Environment variable | Default |
|---|---|---|
| `--ref SHA` | `LATAGG_REF` | none: required when piped. From a checkout, its `HEAD` |
| `--workdir DIR` | `LATAGG_WORKDIR` | `~/lattice-aggregation-desktop` |
| `--from-local DIR` | `LATAGG_REPO_DIR` | clone from GitHub |
| `--jobs N` | `LATAGG_JOBS` | the number of cores, at most one job per 2 GB of RAM |
| `--no-deps` | `LATAGG_NO_DEPS=1` | install packages |
| `--no-sweep` | `LATAGG_NO_SWEEP=1` | run the sweep after the preflight |
| `--sweep-args "..."` | `LATAGG_SWEEP_ARGS` | none, e.g. `"--parties 63,127 --include-random"` |
| `--yes` | `LATAGG_YES=1` | pause before installing packages |
| `--check` | | only report the host, missing packages and limits; change nothing |
| `--no-evidence` | `LATAGG_NO_EVIDENCE=1` | after the sweep: adversarial catalogue, custody end-to-end run, evidence package ([docs/evidence](../../docs/evidence/README.md)) |
| `--no-churn` | `LATAGG_NO_CHURN=1` | run the churn demo before the sweep |
| `--binary` | `LATAGG_BINARY=1` | the binary-SHAKE256 pass below; default workdir `~/lattice-aggregation-desktop-binary` |

## Churn demo

Before the sweep, the installer runs `custody_churn_demo` (about 2 minutes). It shares a real
ML-DSA-65 key's s1 and s2 down the (45,45,5) custody tree with 10,125 validators. It then
replaces 10 validators in each of 10 epochs, and for each replacement measures which validators'
shares changed, by comparing every share. The claim is the 5 holders of the replaced leaf's
gadget, against all 10,125 for flat Shamir resharing. It also checks that the departed
validator's old share no longer works.

At the end of each epoch, an audit rebuilds the key from about two thirds of the validators,
including every new holder. The public key must be byte-identical to the original, and a fresh
signature on `checkpoint epoch <e>` must verify with the RustCrypto verifier. The output goes
to `churn.txt` and `churn.json` in the results and the tarball.

Scope: one process, no network, internal and unreviewed. The audit reconstruction tests only
the custodied key. Handing over from the custody tree to the signing committee (roadmap M4)
is not built, so validators are replaced between signing epochs, not inside an MPC run.

## Binary-SHAKE256 pass (`--binary`)

A second pass with phase a's SHAKE256 on binary shares
([docs/cryptography/binary-keccak.md](../../docs/cryptography/binary-keccak.md); prototype,
internal, unreviewed). Run it **after** the baseline sweep has finished: both use every core,
and running them together skews the timings.

```bash
gh api -H "Accept: application/vnd.github.raw" "repos/exocognosis/lattice-aggregation/contents/scripts/desktop/install.sh?ref=<SHA>" \
  | bash -s -- --ref <SHA> --binary --sweep-args "--parties 63,95,127,191,255"
```

- It uses its own workdir (`~/lattice-aggregation-desktop-binary`), so the baseline checkout,
  MP-SPDZ build and results stay untouched.
- It applies `mpc/mp-spdz-patches/*.patch` to its MP-SPDZ copy (the extraction-matrix fix and
  `get_bit(0)` for GF(2^128) daBits), and also builds `malicious-atlas-party-gf128.x`.
- The preflight and the sweep run with `--theta binary`. Default protocols: `atlas-party.x`
  (binary circuit over GF(2^8)) and `malicious-atlas-party-binchk.x` (over GF(2^128), checked by
  the overlay's own product and opening checks plus the daBit check; covered by the security
  note's binary extension). `malicious-atlas-party-gf128.x` (MP-SPDZ's own binary path, not
  covered by the proof, data growing linearly in n) is still built and can be chosen with
  `--protocols`.
- Semi-honest binary needs 2n distinct points in GF(2^8), so n <= 128: larger n are recorded
  as skipped. The GF(2^128) machine runs at every n.
- Result keys end in `-binary` and the summary labels these rows.
- The GF(2^128) memory prior is steep: about 6 MB more per party, measured only up to n = 15.
  The estimated peaks are about 39 GB at n = 63, 81 GB at 95, 139 GB at 127, 302 GB at 191 and
  526 GB at 255. After one size has run, the estimate starts from this host's measurement but
  keeps the 6 MB slope; from two sizes on, it uses this host's own slope. A size that does not
  fit is skipped, and so are the larger ones for that protocol. `--force` runs them anyway.

## WSL2: raise the outer process-ID limit (n > 127)

On WSL2 with a 6.14 or later kernel, each PID namespace has its own `pid_max`. Ubuntu shows
4,194,304, but WSL's outer namespace keeps the kernel default of 1,024 per CPU thread, for
example 65,536 on a 64-thread CPU. Every thread needs an ID there too. So the whole machine
stops at about 65,000 threads: n = 127 (about 64,400 threads) works, but n = 191 (about
145,000) fails at start-up with "Fatal error: cannot start thread". The sweep's limit check
cannot see this limit.

Fix, in `%UserProfile%\.wslconfig` under `[wsl2]`, then `wsl --shutdown`:

```
kernelCommandLine=sysctl.kernel.pid_max=4194304
```

`scripts/desktop/wsl-thread-probe.sh` measures the real ceiling: run it with nothing else
running. Measured on a Threadripper PRO 5975WX (64 threads) on 2026-10-17: 64,756 threads
before the fix, 280,000 (the target) after it.

## What it does

1. **Detects the host:** OS, distribution, WSL2, architecture, cores and RAM.
   - Supported: Ubuntu/Debian (apt), Fedora (dnf), macOS (Homebrew).
2. **Installs build dependencies.** Only the package manager runs under `sudo`.
   - Packages: a C++ compiler (clang), make, cmake, GMP, NTL, libsodium,
     OpenSSL, Boost, Python 3, git and GNU `time`; on Linux also `tc`.
   - If `cargo` is missing, it installs Rust into `~/.cargo` with rustup, without
     `sudo`. The repository pins the toolchain version.
3. **Checks out the repository** at `<SHA>` into `<workdir>/lattice-aggregation`.
4. **Builds MP-SPDZ.** It fetches MP-SPDZ at the pinned commit `6a2256e` into
   `<workdir>/mp-spdz` and copies in the overlay from `mpc/mp-spdz-malicious-atlas/`.
   - It adds only the compiler warnings that the local compiler knows, and a
     one-word C++ fix that clang 21 needs.
   - It builds `atlas-party.x` and `malicious-atlas-party.x`.
5. **Builds the Rust reference** signer and verifier,
   `target/debug/committee_signing_reference`.
6. **Checks limits.** It raises the open-file and process limits for its own
   session, then checks the kernel's limits for the planned sizes: threads,
   process IDs, cgroup `pids.max`, `vm.max_map_count`, `somaxconn` and the
   ephemeral port range.
   - It changes no system setting. When a limit is too low, it prints the
     `sysctl` or `systemctl` command for you to run.
7. **Runs a preflight.** It runs n = 3 in audit mode with both protocols. Each
   signature must be byte-identical to both the Python FIPS 204 reference and
   the Rust reference signer, and must verify with RustCrypto.
8. **Starts the sweep** (`sweep.py`), unless you passed `--no-sweep`. It also
   writes `<workdir>/resume-sweep.sh`.

Re-running the one-liner is safe. It skips finished steps, and the sweep
resumes where it stopped.

## The sweep

By default, `sweep.py` runs n = 63, 127, 255 and 511 with both protocols.
- **One run per size and protocol.** Each is one audit-mode attempt with seed
  `11...11` and rnd `03...03`, which FIPS 204 accepts on the first attempt.
  Every signature must be byte-identical to the reference.
- **Random mode.** `--include-random` adds one random-mode signature per n,
  semi-honest by default.
- **Sequential.** Runs go one at a time. At these sizes the parties' threads
  already use every core.

For each run, it records:
- n, protocol, mode;
- rounds and MB per party for one attempt;
- wall time;
- peak memory per party (from `/usr/bin/time`), and peak memory and threads
  over all parties (sampled from `/proc`);
- whether the signature verified and was byte-identical;
- the host: CPU, cores, RAM, OS, kernel.

**Sizing.** Before each run, it estimates peak memory:
- per-party memory times n, times a safety factor of 1.25;
- plus kernel memory for every thread and socket.

The first estimates come from the Mac measurements. Once this host has
finished two sizes, its own readings replace them. A size that does not fit
in the memory available at that moment is skipped, and so are the larger
sizes of that protocol. A size whose thread count would exceed a limit is
also skipped, and the fix command is printed. `--force` runs it anyway.

**Failures.** A failed run is retried twice. Every failed try is recorded
with the tail of its log, and the sweep moves on to the next run.

**Options:**
- `--parties 63,127,255,511`, `--max-n N`;
- `--protocols atlas-party.x,malicious-atlas-party.x`;
- `--include-random`;
- `--even`: allows even n. Even n is untested and outside the n = 2t + 1 scope
  of the security notes, and such rows are labelled;
- `--resume`, `--retries N`, `--timeout-hours H`;
- `--reserve-gb G`: memory left for everything else; default 10% of RAM, between 1 and 4 GB;
- `--dry-run`: prints the plan, the estimates and the limit check.

## What to expect

These are estimates from the model in `sweep.py`. Your host's own
measurements replace them as the sweep goes.

| n | Threads in all | Peak memory, semi-honest / malicious | Time per attempt, 32 cores |
|---|---|---|---|
| 63 | about 16,000 | 8 / 20 GB | minutes |
| 127 | about 64,000 | 27 / 50 GB | under 10 min |
| 255 | about 260,000 | 92 / 140 GB | about 30 min |
| 511 | about 1,040,000 | 341 / 436 GB | about 2 h |

- **Memory.** These figures are deliberately pessimistic. The per-party
  growth with n was fitted on 3 to 31 parties. Measured: about 80 MB per
  party at n = 63 semi-honest, and 150 to 204 MB per party with the malicious
  protocol at n up to 31. On Linux, n = 15 took 59 MB per party semi-honest
  and 147 MB with the malicious protocol.
- **Compiling.** Each new n compiles the program first, one phase at a time.
  - The phase-a compile needs more than 7.5 GB on Linux: it was killed at
    7.5 GB in an 8 GB VM. The sweep budgets 10 GB for it.
  - Audit runs reuse the compiled programs, across both protocols and on
    retries.
- **Time.** Measured: about 6 to 7 minutes per attempt at n = 63 on 8 cores.
  The work grows about as n², because every party talks to every other.
- **Threads.** Each party runs 4 (n − 1) + 3 threads, as measured on Linux at
  n = 3, 4, 7 and 15 with both protocols.
  - n = 255 and 511 exceed the default `kernel.threads-max`, and the per-user
    and systemd task limits, of most desktops. The limit check prints the
    commands to raise them.
  - An 8-core Mac reports a cap of 20,480 threads in all (`kern.num_threads`).
    That allows n = 63, but not 127.
- **Disk.** About 3 GB on Ubuntu, including the packages: build tools, the
  Rust toolchain and build, MP-SPDZ, compiled programs, and certificates.
- **Traffic.** About 45 to 50 MB per party per attempt. The parties are on
  one host, so this traffic never leaves the machine.
- **WSL2.** The VM gets only part of the machine's memory and cores by
  default. Set `memory=` and `processors=` in `%UserProfile%\.wslconfig`.

## Resume, stop, send back

- **Stop.** Press Ctrl-C. Large n run for hours, so start the sweep inside
  `tmux` or `screen`.
- **Resume.** Run `<workdir>/resume-sweep.sh` (extra arguments go to
  `sweep.py`), or the one-liner again. Successful runs in `results.jsonl` are
  skipped.
- **Results** are in `<workdir>/results/`:
  - `results.jsonl`: one row per try;
  - `summary.md`: a markdown table;
  - `runs/`: the orchestrator's reports, which hold public data only;
  - `logs/`;
  - `desktop-results-<host>-<date>.tar.gz`: everything above in one file.
- **Send back** the tarball. It contains the host name, CPU, RAM, OS and
  kernel version, and the logs contain file paths under the workdir, which
  can include your user name.

## Network latency (optional)

```bash
python3 <workdir>/lattice-aggregation/scripts/desktop/sweep.py --mpspdz <workdir>/mp-spdz \
  --out <workdir>/results --latency 10,50,100
```

This only prints the `tc` commands that would add a one-way delay on the
loopback interface:
- a `prio` qdisc with `netem` on one band;
- filters, so that only TCP to or from ports 14336-16383 is delayed.

Add `--apply-netem` to run them with `sudo`. It then runs the round-cost probe
(`scripts/committee_signing/latency/measure_round_cost.py`) at no delay and at
each delay, removes the delay, and fits the cost of one round. Some WSL2
kernels lack `netem`. On macOS, use `scripts/committee_signing/latency/sweep.sh`
instead.

## E3: certificate v2 and dealerless keys at n = 63 (2026-11-03)

`e3.ps1` (Windows) starts `e3.sh` (WSL2, as root) for one afternoon. It
installs the pushed commit, runs two short gates, and then runs the evidence
packet's E3 checks at n = 63, malicious-with-abort:

| Step | What runs | About |
|---|---|---|
| install | `install.sh --no-sweep --no-churn`; reuses the 2026-10-20 MP-SPDZ build if it is there | 15 min |
| gate-members-v2 | `acceptance.py --only T1.members-v2` at n = 5 | 10 min |
| gate-dealerless | `acceptance.py --only T1.dealerless` at n = 3 | 5 min |
| e3-members-v2 | `T1.members-v2 --members-seats 63`: 4 separated members, seats 21/14/14/14, dealerless key, version-2 certificates | 75 min |
| e3-dealerless | `T1.dealerless --parties 63` | 20 min |

If a gate fails, the n = 63 steps do not start. Every party's CPU time (user plus
system, from `/usr/bin/time`) is in each report's `measurements`. The MPC ports
start at 14000, below Linux's ephemeral range.

A crash or a stall costs one try, not the run:
- each n = 63 step gets 3 tries, and install and each gate get 2;
- each try has a time cap;
- a stall watchdog ends a try whose machine has been idle with no file change
  for 20 minutes;
- parties left by a try are ended before the next one;
- failed tries are kept and pushed;
- results are pushed after every step.

All of this was tested on Ubuntu 24.04 (a hung party, a capped try, a stop
mid-try and its resume, and real failed gates).

Paste into PowerShell:

```powershell
wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/e3.ps1?ref=bench/e3-2026-11-03'" | Set-Content -Encoding UTF8 $env:TEMP\latagg-e3.ps1; powershell -NoProfile -ExecutionPolicy Bypass -File $env:TEMP\latagg-e3.ps1
```

`-Hours H` sets the hard stop (default 5 h from the start); `-Status` and
`-Stop` act on a running E3. Pasting the command again resumes a stopped run.
Results go to the Windows Desktop (`latagg-e3-2026-11-03`) and, every hour and
at the end, to branch `results/andrew-desktop-2026-11-03`. Only reports, logs,
certificates and public files are pushed: member state directories stay in
WSL, and a scan removes anything key-like before the push.

## Files

| File | Role |
|---|---|
| `install.sh` | The installer described above |
| `e3.ps1`, `e3.sh` | The E3 launcher and runner |
| `sweep.py` | Sweep driver: planning, sizing, limit checks, runs, summary, tarball (standard library only) |
| `../../script_tests/test_desktop_sweep.py` | Tests of the planning, sizing, limit, resume and summary logic |
