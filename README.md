# Cyclotomic Limits and Integral $q$-Frobenius for Hypergeometric Systems with Complementary Parameters

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25254661.svg)](https://doi.org/10.5281/zenodo.25254661)

Companion repository for the paper **Cyclotomic Limits and Integral $q$-Frobenius for Hypergeometric Systems with Complementary Parameters** by Lucas Duchet-Annez ([ORCID 0009-0000-3038-308X](https://orcid.org/0009-0000-3038-308X)).

The paper is published on Hexagon as [hexagon:2612.02939](https://hexagonmath.org/2612.02939).

## Contents

- `paper/`: LaTeX source (`main.tex`, `orbits.tex`, `tate-comparison.tex`, `references.bib`, `main.bbl`) and compiled PDF (`main.pdf`).
- `PaperProofs/` and `PaperProofs.lean`: Lean 4 / Mathlib (`v4.36.0`) formalization containing **408 named results across 32 modules**, verified with zero `sorry`s and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `docs/lean-verification-map.md`: Theorem-by-theorem mapping between paper statements and Lean 4 declarations.
- `docs/paper-computations.md`: Index of the 7 independent PARI/GP verification scripts (`docs/check_*.gp`).
- `docs/rigid-lean436.patch`: Compatibility patch referenced in the verification notes.

## Reproducing Verification

### 1. Lean 4 Formalization (Lean 4 / Mathlib `v4.36.0`)

```bash
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build PaperProofs
lake env lean PaperProofs.lean
```

### 2. PARI/GP Numerical and Algebraic Checks

Requires `gp` (PARI/GP):

```bash
cd docs
for f in check_orbits_tate.gp \
         check_legendre_analytic.gp \
         check_legendre_boundary.gp \
         check_hypergeometric_cusps.gp \
         check_unified_integrality.gp \
         check_shear_overlap.gp \
         check_kummer_multileg.gp; do
  echo "=== $f ==="
  gp -fq < "$f"
done
```

### 3. Paper Compilation

Requires `pdflatex`, `bibtex`, and `kpfonts`:

```bash
cd paper
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## AI Assistance Disclosure

Portions of the literature cross-checking, computational script generation, Lean 4 formalization drafting, and LaTeX editing were carried out with AI assistance. All mathematical statements, proofs, Lean 4 verifications (checked by the Lean 4 kernel with zero `sorry`s), and PARI/GP computations were independently verified by the author, who takes full responsibility for the paper and accompanying code.

## License

MIT License: see [LICENSE](LICENSE).
