$ErrorActionPreference = "Stop"

Write-Host "Building Chinese manuscript with XeLaTeX..."
for ($i = 1; $i -le 3; $i++) {
    xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex
    if ($LASTEXITCODE -ne 0) { throw "XeLaTeX failed on paper-zh.tex" }
}

Write-Host "Building English manuscript with pdfLaTeX..."
for ($i = 1; $i -le 3; $i++) {
    pdflatex -interaction=nonstopmode -halt-on-error paper-en.tex
    if ($LASTEXITCODE -ne 0) { throw "pdfLaTeX failed on paper-en.tex" }
}

Write-Host "Build complete: paper-zh.pdf and paper-en.pdf"
