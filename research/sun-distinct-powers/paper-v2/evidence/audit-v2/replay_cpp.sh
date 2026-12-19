#!/bin/sh
# Recheck archived finite positives. Does not run Lean or test n=12/13.
set -eu
cd "$(dirname "$0")"
mkdir -p .audit-cache
TMPDIR="$(pwd)/.audit-cache"; export TMPDIR
cxx="$(printenv CXX || true)"
if test -z "$cxx"; then cxx=g++; fi
"$cxx" -O3 -std=c++17 ../explore-all-n/multiset_check.cpp -o .audit-cache/replay_anchor
"$cxx" -O3 -std=c++17 ../explore-all-n/round2_multiset.cpp -o .audit-cache/replay_orbit
for case in '6 11 13' '7 11 13 17' '8 11 13 17 19' '9 11 13 17 19 23' '10 13 17 19 23 29 31'; do
    set -- $case
    k=$1; shift
    for q do .audit-cache/replay_anchor "$q" "$k" 1; done
done
for q in 13 17 19 23 29 31; do .audit-cache/replay_orbit "$q" 11; done
