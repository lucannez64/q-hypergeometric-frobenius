# Computational checks for the hypergeometric systems

Run each script from this directory with `gp -fq < filename.gp`. The finite checks illustrate the written proofs. For the Lean declarations and their hypotheses see [the verification map](lean-verification-map.md).

| Script | Checks and sample ranges |
|---|---|
| [Frobenius orbits and Tate periods](check_orbits_tate.gp) | 69 parameter and prime triples through denominator 12, the failed fixed block at D = 5 and p = 3, three rational Schwarzian identities, and truncated period and connection comparisons. |
| [Legendre periods](check_legendre_analytic.gp) | Wronskians, radial limit at x = 1/3, curvature and crystalline Frobenius at 3, 5 and 7, unit-root truncations at 5 and the logarithmic residue. |
| [Legendre boundary](check_legendre_boundary.gp) | Exact cyclotomic coefficients through degree 11p − 1 at 3, 5 and 7, plus radial tests down to 1 − r = 10⁻¹⁸. |
| [Hypergeometric cusps](check_hypergeometric_cusps.gp) | Real and p-adic cusp constants, first-order jet, admissible orders through 15, excluded branches, foreign poles at orders 5, 7 and 35 and the inverse j-series. |
| [Integrality](check_unified_integrality.gp) | Truncated period and mirror-map integrality, multinomial identities, valuations, overlap for the eleven admissible pairs with p ≤ 7 and Legendre traces at 3 and 5. |
| [Shears](check_shear_overlap.gp) | Commutation defect, rational pair, quadratic expansion and Legendre overlap at 3, 5 and 7. |
| [Kummer modifications](check_kummer_multileg.gp) | Units 2 and 16 at primes through 7, cleared cusp values through k = 3, kernel transport and both orderings of the pair (3, 5). |
