# IQP paper package — v0.1.1

This package contains the corrected bilingual research-note drafts.

## Files
- `paper-zh.pdf`, `paper-en.pdf`: final reading copies, compiled directly from LaTeX.
- `paper-zh.tex`, `paper-en.tex`: editable LaTeX source files.
- `figures/graph-pair.pdf`: vector graph illustration used by both manuscripts.
- `verification/verify_iqp_paper_certificate.py`: exact-integer certificate check.
- `verification/mate-canonical.json`: canonical 1024-entry output-label map.
- `verification/certificate-summary.json`: compact certificate summary.
- `build.ps1`, `build.sh`: reproducible build scripts.

## Native mathematical typesetting
All mathematical formulas are written in native LaTeX math environments and compiled by XeLaTeX (Chinese) or pdfLaTeX (English). The PDFs contain selectable/searchable formula text; formulas are not screenshots or raster images. The graph-pair diagram is retained as a vector PDF figure.

## Build
On Windows with a LaTeX distribution installed, run:
`powershell -ExecutionPolicy Bypass -File .\build.ps1`

On Linux/macOS with XeLaTeX and pdfLaTeX installed, run:
`bash build.sh`

## Exact certificate
The verification script uses only the Python standard library. Run it from the `verification` directory:
`python verify_iqp_paper_certificate.py`

Canonical mate SHA-256:
`2378765ccc44d0a1fd5d1b4e8e864f17134ba85017196912b268a8be69eda30a`

Total distinct (Hamming weight, numerator-vector) classes: 48.

## Scope and limitations
The main claim is equality of probability multisets within each Hamming-weight sector, not equality of labelled output distributions. The output-label map is not a graph isomorphism. The archived minimality search is computational evidence, not a Lean theorem. The standalone cycle-space Lean certificate has passed its own standard-axiom audit, but the complete amplitude/probability multiset chain is not yet fully connected in Lean. The manuscripts therefore do not claim peer review or a completed end-to-end formal proof.
