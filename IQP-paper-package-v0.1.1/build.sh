#!/usr/bin/env bash
set -euo pipefail

for _ in 1 2 3; do
  xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex
done

for _ in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error paper-en.tex
done

echo "Build complete: paper-zh.pdf and paper-en.pdf"
