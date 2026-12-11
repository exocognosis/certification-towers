#!/usr/bin/env bash
# Raises the kernel's thread and process-ID limits for large committees (n = 191 needs about
# 145,000 threads, n = 255 about 260,000; one thread per process ID) and keeps them across WSL
# restarts. Run as root inside WSL:
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-fix-limits.sh?ref=proto/binary-keccak' | bash"
show() {
    echo "  pid_max $(cat /proc/sys/kernel/pid_max)  threads-max $(cat /proc/sys/kernel/threads-max)" \
         " max_map_count $(cat /proc/sys/vm/max_map_count)  overcommit $(cat /proc/sys/vm/overcommit_memory)"
}
echo "before:"; show
echo "threads in use now: $(ps -eLf --no-headers | wc -l)"
sysctl -qw kernel.pid_max=4194304 kernel.threads-max=4194304 vm.max_map_count=1048576
printf 'kernel.pid_max = 4194304\nkernel.threads-max = 4194304\nvm.max_map_count = 1048576\n' \
    > /etc/sysctl.d/99-lattice-aggregation.conf
for f in $(find /sys/fs/cgroup -name pids.max); do echo max > "$f"; done 2>/dev/null
echo "after:"; show
python3 /root/lattice-aggregation-desktop/lattice-aggregation/scripts/desktop/sweep.py --check-limits \
    --parties 191,255 2>&1 | grep -iE 'block|warn|ok|fix' | head -8
