#!/bin/bash
# Runs the real lake (LAKE_REAL) and keeps the full output of each call under GOLDBACH_BUILD_LOGS,
# the way the platform's lake-locked.sh does. check-lean passes on only the last lines of a failed
# build; judge_task.py reprints the first errors from these files (as the platform workflow does).
set -u
d=$(mktemp -d "$GOLDBACH_BUILD_LOGS/b.XXXXXX") || exit 3
printf 'lake %s\n' "$*" > "$d/cmd"
"$LAKE_REAL" "$@" > >(tee "$d/out") 2> >(tee "$d/err" >&2)
c=$?
wait
printf '(exit %s)\n' "$c" >> "$d/cmd"
exit "$c"
