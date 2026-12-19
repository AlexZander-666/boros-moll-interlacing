#!/usr/bin/env bash
# Run from paper/. The temporary directory keeps auxiliary files outside the source tree.
set -eu
export SOURCE_DATE_EPOCH=1797638400 FORCE_SOURCE_DATE=1 TZ=UTC
base="$PWD"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp main.tex appendices.tex estimates.tex references.bib "$out/"
cp ../verification/certificates/{witness,rational_intervals}.txt "$out/"
cd "$out"
typeset_article() {
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex > pass.log || { tail -35 pass.log; exit 1; }
}
typeset_article
bibtex main
typeset_article
typeset_article
typeset_article
if grep -E 'Overfull|undefined|multiply defined|^!|Warning:|Missing character' pass.log; then exit 1; fi
mkdir extracted
(cd extracted && pdfdetach -saveall ../main.pdf)
for f in rational_intervals.txt witness.txt; do cmp "$f" "extracted/$f"; done
cp main.pdf "$base/main.pdf"
cp main.bbl "$base/main.bbl"
