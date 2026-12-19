#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1797638400}"
work="$(mktemp -d .latex-build.XXXXXXXX)"
trap 'rm -r -- "$work"' EXIT
if [[ -n "${TECTONIC:-}" ]] || command -v tectonic >/dev/null 2>&1; then
    engine="${TECTONIC:-tectonic}"
    "$engine" --version
    if ! "$engine" -X compile --keep-logs --outdir "$work" main.tex >"$work/console.log" 2>&1; then
        cat "$work/console.log" >&2
        exit 1
    fi
elif command -v latexmk >/dev/null 2>&1; then
    latexmk -version | sed -n '/^Latexmk/p'
    if ! latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir="$work" main.tex >"$work/console.log" 2>&1; then
        cat "$work/console.log" >&2
        exit 1
    fi
elif command -v pdflatex >/dev/null 2>&1; then
    pdflatex --version | sed -n '1p'
    for pass in 1 2 3; do
        if ! pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory="$work" main.tex >"$work/console.log" 2>&1; then
            cat "$work/console.log" >&2
            exit 1
        fi
    done
else
    echo "Install Tectonic or TeX Live (latexmk or pdflatex)." >&2
    exit 1
fi
log="$work/main.log"
test -s "$log"
test -s "$work/main.pdf"
errors="$(grep -Ec '^!|[.]tex:[0-9]+: (LaTeX Error|Undefined control sequence)' "$log" || true)"
undefined="$(grep -Eic 'Warning: (Reference|Citation).*undefined|There were undefined references' "$log" || true)"
over_h="$(grep -Fc 'Overfull \hbox' "$log" || true)"
over_v="$(grep -Fc 'Overfull \vbox' "$log" || true)"
missing="$(grep -Fc 'Missing character:' "$log" || true)"
printf 'LaTeX errors: %s; undefined references: %s; Overfull hbox: %s; Overfull vbox: %s; missing characters: %s\n' \
    "$errors" "$undefined" "$over_h" "$over_v" "$missing"
if (( errors || undefined || over_h || over_v || missing )); then
    grep -Ei '^!|LaTeX Error|undefined|Overfull|Missing character:' "$log" >&2 || true
    exit 1
fi
cp -- "$work/main.pdf" main.pdf
