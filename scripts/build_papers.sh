#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p build/papers
export SOURCE_DATE_EPOCH=1798588800
export TZ=UTC
for file in Divisibility-on-arithmetic-progressions Step-prime-supplement Divisibility-Lean4-review
do
  case "$file" in
    Divisibility-on-arithmetic-progressions) engine=pdflatex; passes="1 2 3" ;;
    *) engine=xelatex; passes="1 2" ;;
  esac
  for pass in $passes
  do
    "$engine" -no-shell-escape -interaction=nonstopmode -halt-on-error \
      -file-line-error -output-directory=build/papers "paper/$file.tex" > "build/papers/$file.$pass.stdout"
  done
  printf 'Built %s\n' "build/papers/$file.pdf"
done
