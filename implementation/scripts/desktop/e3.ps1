# E3 launcher for the desktop (Windows + WSL2). Plain ASCII on purpose.
#
# Paste into PowerShell (not as administrator is fine):
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/e3.ps1?ref=bench/e3-2026-11-03'" | Set-Content -Encoding UTF8 $env:TEMP\latagg-e3.ps1; powershell -NoProfile -ExecutionPolicy Bypass -File $env:TEMP\latagg-e3.ps1
#
# -Hours H is the hard stop, counted from now (default 5): a step that would not finish by
# then is not started, and at that time the run stops, ends every party and pushes what it has.
#
# What it does:
#   1. checks WSL, the distribution and the GitHub login inside it;
#   2. resolves the branch to a commit, fetches e3.sh at that commit and starts the run in the background;
#   3. keeps WSL alive and keeps the PC awake until the run ends (a minimized window);
#   4. opens a verbose log window and a live dashboard window.
# Unlike the 2026-10-20 night run it does not touch .wslconfig: n = 63 needs no pid_max change.
# Pasting it again is safe: a running E3 is left alone and only the windows are reopened;
# a stopped one resumes where it stopped.
param(
    [string]$Branch = "bench/e3-2026-11-03",
    [string]$Distro = "Ubuntu-24.04",
    [double]$Hours = 5,
    [switch]$Stop,
    [switch]$Status
)
$ErrorActionPreference = "Stop"
$Repo = "exocognosis/lattice-aggregation"
$W = "/root/latagg-e3-2026-11-03"

function Say($msg) { Write-Host ("[" + (Get-Date -Format "HH:mm:ss") + "] " + $msg) -ForegroundColor Cyan }
function Fail($msg) { Write-Host ("STOPPED: " + $msg) -ForegroundColor Red; exit 1 }
function InWsl($cmd) { & wsl.exe -d $Distro -u root -- bash -c $cmd }

if ($Stop) { InWsl "bash $W/e3.sh stop"; exit 0 }
if ($Status) { InWsl "bash $W/e3.sh status"; exit 0 }

# --- 1. WSL, distribution, GitHub login ------------------------------------------------------
if (-not (Get-Command wsl.exe -ErrorAction SilentlyContinue)) { Fail "wsl.exe not found" }
$distros = (& wsl.exe -l -q) -join "`n" -replace [char]0, ""
if ($distros -notmatch [regex]::Escape($Distro)) { Fail "WSL distribution $Distro not found. Installed: $distros" }
Say "WSL distribution $Distro found"

InWsl "command -v gh >/dev/null && gh auth status >/dev/null 2>&1 && gh auth setup-git >/dev/null 2>&1"
if ($LASTEXITCODE -ne 0) {
    Fail ("the GitHub login inside WSL is missing or expired. Run this once, then paste the command again:`n" +
          "  wsl -d $Distro -u root -- bash -c 'gh auth login && gh auth setup-git'")
}
Say "GitHub login inside WSL works"

# --- 2. resolve the commit, fetch e3.sh, start -------------------------------------------------
$sha = ((InWsl "gh api 'repos/$Repo/commits/$Branch' --jq .sha") | Where-Object { $_ -match "^[0-9a-f]{40}$" } | Select-Object -First 1)
if ($sha -notmatch "^[0-9a-f]{40}$") { Fail "could not resolve $Branch to a commit (got '$sha')" }
Say "branch $Branch is at $sha"

InWsl ("mkdir -p $W && gh api -H 'Accept: application/vnd.github.raw' " +
       "'repos/$Repo/contents/scripts/desktop/e3.sh?ref=$sha' > $W/e3.sh.new && " +
       "test -s $W/e3.sh.new && mv $W/e3.sh.new $W/e3.sh && chmod +x $W/e3.sh")
if ($LASTEXITCODE -ne 0) { Fail "could not fetch e3.sh at $sha" }

# Keep WSL running while E3 runs: WSL stops a distribution soon after its last wsl.exe
# exits, background jobs included. This hidden wsl.exe waits for the run's marker.
$holder = "sleep 180; while [ -e $W/state/RUNNING ]; do sleep 60; done"
Start-Process wsl.exe -ArgumentList @("-d", $Distro, "-u", "root", "--", "bash", "-c", "`"$holder`"") -WindowStyle Hidden
Say "started the WSL keep-alive"

$deadline = (Get-Date).AddHours($Hours)
$deadlineEpoch = ([DateTimeOffset]$deadline).ToUnixTimeSeconds()
Say ("hard stop at " + $deadline.ToString("ddd HH:mm") + " (" + $Hours + " h from now)")

$desk = [Environment]::GetFolderPath("Desktop")
$deskLinux = "/mnt/" + $desk.Substring(0, 1).ToLower() + ($desk.Substring(2) -replace "\\", "/")
InWsl "bash $W/e3.sh start $sha '$deskLinux' $deadlineEpoch"
if ($LASTEXITCODE -ne 0) { Fail "e3.sh did not start" }

# --- 3. keep the PC awake (screen may turn off) ------------------------------------------------
$awake = @"
`$host.UI.RawUI.WindowTitle = 'latagg E3: keeping this PC awake (close only when the run is done)'
Add-Type -Namespace W32 -Name Power -MemberDefinition '[DllImport("kernel32.dll")] public static extern uint SetThreadExecutionState(uint f);'
[W32.Power]::SetThreadExecutionState([uint32]2147483649) | Out-Null
Write-Host 'Keeping the PC awake while E3 is going. The screen may turn off; that is fine.'
Start-Sleep -Seconds 180
while ((& wsl.exe -d $Distro -u root -- bash -c 'test -e $W/state/RUNNING && echo yes') -eq 'yes') {
    [W32.Power]::SetThreadExecutionState([uint32]2147483649) | Out-Null
    Write-Host ((Get-Date -Format 'HH:mm') + ' run still going; PC kept awake')
    Start-Sleep -Seconds 300
}
[W32.Power]::SetThreadExecutionState([uint32]2147483648) | Out-Null
Write-Host 'E3 finished or stopped. Sleep settings are back to normal; you can close this window.'
"@
$enc = [Convert]::ToBase64String([Text.Encoding]::Unicode.GetBytes($awake))
Start-Process powershell.exe -ArgumentList @("-NoProfile", "-NoExit", "-EncodedCommand", $enc) -WindowStyle Minimized
Say "started the keep-awake window (minimized)"

# --- 4. verbose log and dashboard windows ------------------------------------------------------
$logCmd = "tail -n 400 -F $W/e3.log"
$dashCmd = "bash $W/e3.sh watch"
if (Get-Command wt.exe -ErrorAction SilentlyContinue) {
    $wtArgs = "-w latagg-e3 new-tab --title ""latagg E3 log"" wsl.exe -d $Distro -u root -- bash -c ""$logCmd"" ; " +
              "split-pane -H --title ""latagg E3 dashboard"" wsl.exe -d $Distro -u root -- bash -c ""$dashCmd"""
    Start-Process wt.exe -ArgumentList $wtArgs
} else {
    Start-Process powershell.exe -ArgumentList @("-NoExit", "-Command", "wsl.exe -d $Distro -u root -- bash -c '$logCmd'")
    Start-Process powershell.exe -ArgumentList @("-NoExit", "-Command", "wsl.exe -d $Distro -u root -- bash -c '$dashCmd'")
}
Say "opened the verbose log and the dashboard"

Write-Host ""
Write-Host ("E3 is going: about 2-2.5 hours (install, two short gates, then the two n = 63 runs); hard stop " + $deadline.ToString("ddd HH:mm") + ".") -ForegroundColor Green
Write-Host "  If a gate fails, the n = 63 runs do not start and the log says why (minutes, not hours)."
Write-Host "  Status every 5 minutes: $desk\latagg-e3-2026-11-03\latest.md"
Write-Host "  (inside WSL: $W/status-cache/; results pushed hourly and at the end to branch results/andrew-desktop-2026-11-03)"
Write-Host "  Status now:  powershell -ExecutionPolicy Bypass -File $env:TEMP\latagg-e3.ps1 -Status"
Write-Host "  Stop:        powershell -ExecutionPolicy Bypass -File $env:TEMP\latagg-e3.ps1 -Stop"
Write-Host "  Resume:      paste the same command again"
Write-Host ""
Write-Host "Leave the PC on and logged in: no restart, no log-off, no shutdown. Locking the screen is fine." -ForegroundColor Yellow
Write-Host "Pause Windows Update for the afternoon (Settings > Windows Update > Pause updates)." -ForegroundColor Yellow
Write-Host "Avoid heavy programs: the run uses most cores, and other load skews the timings." -ForegroundColor Yellow
