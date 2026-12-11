#!/bin/sh
# Adds or removes a one-way delay on loopback TCP traffic in one port range,
# with macOS dummynet. Run it yourself, with sudo; it changes packet filtering
# until "off".
#
#   sudo ./loopback_delay.sh on <milliseconds> [port_lo port_hi]   (default 15000 15999)
#   sudo ./loopback_delay.sh off
#   sudo ./loopback_delay.sh status
#
# Only packets to or from the port range are delayed, once each (on lo0
# output), so a message takes the given delay one way. "off" removes the
# rules and the pipe and releases this script's reference to pf, which stays
# enabled only if something else enabled it.
set -e
ANCHOR=com.apple/committee-latency
PIPE=7
TOKEN_FILE=/var/run/committee-latency.pftoken

case "$1" in
on)
    ms=${2:?milliseconds}
    lo=${3:-15000}
    hi=${4:-15999}
    dnctl pipe $PIPE config delay "$ms"
    printf 'dummynet out quick on lo0 proto tcp from any to any port %s:%s pipe %s\ndummynet out quick on lo0 proto tcp from any port %s:%s to any pipe %s\n' \
        "$lo" "$hi" $PIPE "$lo" "$hi" $PIPE | pfctl -q -a $ANCHOR -f -
    if [ ! -s $TOKEN_FILE ]; then
        pfctl -E 2>&1 | awk '/Token/ {print $3}' > $TOKEN_FILE
    fi
    echo "delay ${ms} ms one way on lo0 ports ${lo}-${hi}"
    ;;
off)
    pfctl -q -a $ANCHOR -F all 2>/dev/null || true
    dnctl pipe $PIPE delete 2>/dev/null || true
    if [ -s $TOKEN_FILE ]; then
        pfctl -X "$(cat $TOKEN_FILE)" 2>/dev/null || true
        rm -f $TOKEN_FILE
    fi
    echo "loopback delay removed"
    ;;
status)
    dnctl pipe show $PIPE 2>/dev/null || echo "no pipe $PIPE"
    pfctl -a $ANCHOR -s dummynet 2>/dev/null || true
    ;;
*)
    echo "usage: sudo $0 on <ms> [port_lo port_hi] | off | status" >&2
    exit 2
    ;;
esac
