# Lean verification map for the hypergeometric paper

The map follows the [manuscript](../paper/main.tex), [orbit theorem](../paper/orbits.tex) and [geometric comparison](../paper/tate-comparison.tex).
Parentheses give the earlier request numbers where they differ.

## Reproduce the audit

Run these commands at the project root using Lean and Mathlib v4.36.0.

```sh
lake build PaperProofs
lake env lean PaperProofs.lean
```

Both commands passed. The [root](../PaperProofs.lean) imports 32
modules and audits 408 named results. Of these, 398 depend on
`propext`, `Classical.choice` and `Quot.sound`. Nine use only
`propext` and `Quot.sound`. The remaining result, `PaperProofs.Orbit.Block.den`,
uses only `propext`. There are no proof holes or new axioms.
The library has no dependency on WittBridge. The checks concern the
statements elaborated by Lean. The links to the paper below are a
human-readable comparison, with no machine translation of the TeX.

## Declaration key

Each row names a file by the key below. Prepend its namespace to each
short declaration name for the exact Lean name.

| Key | File | Namespace |
|---|---|---|
| C | [CyclotomicIntegrality.lean](../PaperProofs/CyclotomicIntegrality.lean) | `PaperProofs` |
| A | [AnalyticLimits.lean](../PaperProofs/AnalyticLimits.lean) | `PaperProofs.Analytic` |
| T | [AnalyticLimits.lean](../PaperProofs/AnalyticLimits.lean) | `PaperProofs.Continuation` |
| H | [HeineTransport.lean](../PaperProofs/HeineTransport.lean) | `PaperProofs.Heine` |
| J | [ShiraiJet.lean](../PaperProofs/ShiraiJet.lean) | `PaperProofs` |
| S | [CommutingShears.lean](../PaperProofs/CommutingShears.lean) | `PaperProofs` |
| L | [LatticeDichotomy.lean](../PaperProofs/LatticeDichotomy.lean) | `PaperProofs` |
| P | [PoleClearingAndObstructions.lean](../PaperProofs/PoleClearingAndObstructions.lean) | `PaperProofs` |
| O | [OrbitBlocks.lean](../PaperProofs/OrbitBlocks.lean) | `PaperProofs.Orbit` |
| I | [InitialDisk.lean](../PaperProofs/InitialDisk.lean) | `PaperProofs.InitialDisk` |
| F | [AnalyticFrame.lean](../PaperProofs/AnalyticFrame.lean) | `PaperProofs.InitialDisk` |
| E | [TateComparison.lean](../PaperProofs/TateComparison.lean) | `PaperProofs.Tate` |
| W | [Schwarzian.lean](../PaperProofs/Schwarzian.lean) | `PaperProofs.Tate` |
| R | [RadialIntegrality.lean](../PaperProofs/RadialIntegrality.lean) | `PaperProofs.Radial` |
| Z | [IntegralCriterion.lean](../PaperProofs/IntegralCriterion.lean) | `PaperProofs.Radial` |
| N | [Fundamental.lean](../PaperProofs/Fundamental.lean) | `PaperProofs.Fundamental` |
| B | [Bidisk.lean](../PaperProofs/Bidisk.lean) | `PaperProofs.Bidisk` |
| V | [IntegralFrame.lean](../PaperProofs/IntegralFrame.lean) | `PaperProofs.IntegralFrame` |
| Y | [Foreign.lean](../PaperProofs/Foreign.lean) | `PaperProofs.Foreign` |
| M | [Boundary.lean](../PaperProofs/Boundary.lean) | `PaperProofs.Boundary` |
| D | [ClosedDisk.lean](../PaperProofs/ClosedDisk.lean) | `PaperProofs.ClosedDisk` |
| G | [RestrictedPeriod.lean](../PaperProofs/RestrictedPeriod.lean) | `PaperProofs.RestrictedPeriod` |
| TLog | [TateLog.lean](../PaperProofs/TateLog.lean) | `PaperProofs.TateLog` |
| LL | [LogLimit.lean](../PaperProofs/LogLimit.lean) | `PaperProofs.LogLimit` |
| U | [Cusp.lean](../PaperProofs/Cusp.lean) | `PaperProofs.Cusp` |
| GP | [GaussPeriod.lean](../PaperProofs/GaussPeriod.lean) | `PaperProofs.GaussPeriod` |
| GC | [GaussComparison.lean](../PaperProofs/GaussComparison.lean) | `PaperProofs.GaussComparison` |
| GW | [GaussWeight.lean](../PaperProofs/GaussWeight.lean) | `PaperProofs.GaussWeight` |
| GCl | [GaussClearing.lean](../PaperProofs/GaussClearing.lean) | `PaperProofs.GaussClearing` |
| GR | [GaussRestriction.lean](../PaperProofs/GaussRestriction.lean) | `PaperProofs.GaussRestriction` |
| GO | [GaussOverlap.lean](../PaperProofs/GaussOverlap.lean) | `PaperProofs.GaussOverlap` |
| RG | [RigidGluing.lean](../PaperProofs/RigidGluing.lean) | `PaperProofs.RigidGluing` |
| TI | [TateIsomorphism.lean](../PaperProofs/TateIsomorphism.lean) | `PaperProofs.TateIsomorphism` |

## Coverage

| Statement | File and declarations | Machine-checked content | Outside the proof |
|---|---|---|---|
| A, cyclotomic factorization | H, A, O | Both rows of the radial limit, curvature and termination | Variable logarithmic branch and passage to rational germs |
| B, Shirai and foreign poles | C, L, R, Z, see §4 | Formal intertwiner rigidity, integral periods and Frobenius difference, cyclotomic criterion and Dieudonné–Dwork induction | Geometric identification, rational germs and comparison of the reduced matrix with the boundary value |
| C, shears and lattices | S, L, see §5 | Coefficient classification, defects, rational cancellations and gauge algebra | Formal substitutions and full geometric lattice theorem |
| D, analytic continuation | A, T, P, I, F, GP, GC, GW, GCl, GR, GO, RG | Joint two-variable Gauss-norm convergence of $N_D$, $(1-x)\det N_D = 1$, global sections of $N_D$, $T_p$, and $B_p$ on any admissible affinoid exhaustion, exact Frobenius overlap and cleared equations, and the local Rees-modification `LinearEquiv` | Abstract Tate-site Grothendieck topology on rigid spaces |
| §2 transport determinant | H `detA`, `transport_det` | Formula for every positive D with q different from 1 and denominator nonzero. The definitions `A` and `transport` implement the displayed matrix. | Removable value at q equal to 1 |
| Proposition 2.1, bidisk | N `coefficients`, `equations`, `logarithmic_shift`, `wronskian`. B `normal` | Formal identities for the actual series under `Good`, and a summable common bound on each smaller complex bidisk | Evaluation of the formal matrix identities as analytic functions and branch conventions |
| Proposition 2.2, real limit | B `classical_limit` | Both series converge uniformly to the classical products and sums on each smaller closed x-disk | Real period identification and connection constants |
| Theorem 3.1, block factorization | H `first_zero`, `leading`. O `coeff_eq`, `scaled_eq`, `Block.coefficients`, `Block.majorants`, `regroup`, `Block.radial`, `Block.divided` | Actual products and logarithmic sums, phase matching, incomplete blocks, uniform convergence on every smaller closed disk for both rows with transformed parameter t | Specialization by parameter symmetry for the four denominators, identification with the truncated polynomial in H, varying L and rational-germ interpretation |
| Proposition 3.4 (3.2), excluded branches | H `excluded` | Exact equivalence for denominator divisibility and both numerator exclusions for every positive index | Conversion of multiplicities to an analytic double pole |
| Proposition 3.5 (3.3), curvature | H `first_zero`, `leading`, `poly_eval`, `exact_degree`, `heine`, `shift`, `away`, `iterate`, `nonzero`, `curvature`, `origin`, `unique_line` | Termination, degree, equation, transport, nonvanishing, fixed line, determinant, trace, square-zero difference and nonidentity at zero | The comparison with geometric Frobenius in the following remark |
| §4, Shirai reduction | V `reduction`, Z `residue` | Algebraic reduction and scalar specialization | Identification with Shirai’s construction and radial map |
| Theorem 4.1, foreign pole law | L `constant_intertwiner`. Y `matrix_pole`, `native`, `criterion`. M `full_matrix` | All scaled residues in the triangular frame. For the four families every coefficient of the original matrix has a finite radial limit iff p divides m. The theorem accepts continuous c at the root and uses sign +1 | Locally uniform rank-one boundary formula, passage to rational germs and application to every horizontal cusp map |
| Lemma 4.2, cyclotomic integrality | C, R `cancel`, `finite_limit`. Z `forced_factor`, `cross`, `criterion` | Both directions for all cyclotomic presentations including repeated factors | Regularity expressed by finite radial limits, without introducing a Laurent series field |
| Theorem 4.3, integral Frobenius | R `A_integral`, `R_integral`. Z `actual_Q`, `coordinate`, `four_integrality`, `residue`, `congruence` | Part 1 in the q−1 coordinate, scalar reduction criterion and period congruence. N `horizontal` and V `phi_eq`, `ordered_det`, `unit_root`, `hodge`, `reduction` check field horizontality and the ring identities | Realizing all scalar expansions and field identities together over the completed integral base, matching the reduced matrix to the boundary |
| Corollary 4.4, mirror-map integrality | C `padic_exp_term_div_p`, `poly_pow_p_coeff_mod_p`, `dieudonne_dwork_integrality` | Legendre valuation $v_p(p^k/k!) \ge 1$ for all $p$ (including $p=2$), Frobenius congruence for polynomials over $\Z_p$, and full Dieudonné–Dwork integrality induction over $\Q_p[[X]]$ | Specializing $Q_D - Q_D'/[p]_q$ at $q = 1$ and constructing $\exp(p h(x))$ |
| Proposition 4.5 (4.3), cusp constants | — | No Lean proof | Geometric input, special functions and numerical checks |
| Proposition 4.7, Shirai jet | J `jet_solution`, `jet_iff`, `padic_jet`, `conjugate_entry`, `polynomial_failure`, `qnum_zero`, `filtered_failure` | Matrix equation with binomial coefficient written as p(p−1) times a half. Explicit diagonal solution, necessity and sufficiency over characteristic-zero domains with a half, including odd p-adic integers. Polynomial nondivisibility and specialization at a primitive root. | Positive x-degree extension, convergence of part 2, the completed quotient identification and nonvanishing of the specific logarithm |
| Theorem 5.1, formal classification | S `degree_classification`, `jet_coefficients`, `quadratic` | Equivalence and unique potential coefficient in every nonzero integer degree. The first three coefficient equations imply the first-jet equivalence and quadratic formula. | Deriving the coefficient equations by formal exponential substitution and assembling the Laurent series is left to the text |
| Theorem 5.3 (5.2), cyclotomic defect | S `defect`, J `qnum_zero` | Exact matrix difference for arbitrary regular values and the specified initial shear. The zero at the transported root follows from coprimality. | Evaluation of meromorphic functions on regular loci |
| Corollary 5.4 (5.3), disjoint variables | S `disjoint` | Exact defect allowing arbitrary value of the other shear at the test point, using divisibility after evaluation | Analytic interpretation of the evaluations |
| Proposition 5.5 (5.4), rational example | S `rational_commute`, `split_pole`, `native_identity`, `native_denominators`, `foreign_identity`, `foreign_nonzero` | Commutation for every potential, explicit cancellation formula with nonvanishing native denominators, and a cleared foreign expression with nonzero value and denominators for nonzero gamma | Local-ring language of simple poles, the derivative of the clearing factor and the expansion at 1 |
| Theorem 5.7 (5.5), lattice dichotomy | S `qnum_mul`, L `simultaneous`, `finite_exception`, `fraction_regular`, `matrix_regular`, `gauge_regular`, `pole_persists` | Matrix identities given the shift equation and invertible frames. Leading Laurent coefficient, finite exceptional set, fraction-field gauge and inverse at both roots for cofinitely many orders. Undoing conjugation preserves a failure of regularity. | Connecting N `shift` and M `full_matrix` to the Laurent fraction-field realization, its substitutions and analytic variant |
| Theorem 6.1, analytic overlap | I `norm_power`, `norm_qnum`, `norm_orbit`. F `telescope`, `shear_sum`, `normal_disk`. G `restricted`, `sharp`. GP `estimates`, `bound`, `normal`. GC `determinant`, `evaluated`. GR `period_map`. GO `weight_unit`, `scalar`, `unit`, `overlap`, `shear_map`, `transition_map` | Exact small-disk norms in complete ultrametric Banach $K$-algebras (including two-variable Tate algebras), joint normal convergence of all four entries of $N_D$, $(1-x)\det N_D = 1$, sharp central $x$-radius, invertible transition $T_p$, exact Frobenius overlap identity and compatibility with continuous $K$-algebra restrictions | Interpreting the Banach-algebra overlap as a rigid-analytic bundle transition on $W_p$ |
| Theorems 6.3 and 6.4, continuation | T `extendCleared`, `powerEnters`. I `weight_series`, `linear_solution`, `local_cleared`, `global_cleared`, `jet_iff`, `homogeneous`, `normalized`. D `solution`. GW `limit`, `shift`, `decay`, `converges`. GCl `normal`, `equation`, `matrix`, `origin`. GR `cleared_map` | Locally analytic solution on the open unit disk, exact first-jet criterion, uniqueness after normalization, and Banach-algebra normal convergence of the cleared Frobenius matrix equation across the full open disk (including torsion points) with continuous restriction compatibility | Global rigid-analytic sheaf gluing of the Rees modification |
| Theorem 6.3, pole wall | P `unipotent_centralizer`, `cusp_obstruction`, `two_point`. I `fibers`. F `pole` | Matrix obstructions and simple pole as a quotient by the local parameter when the numerator is nonzero | Nonvanishing of the specific geometric logarithm |
| Theorem 6.4, global clearing | I `weight_limit`, `simple_zero`. F `analytic_frame`, `modification`. P `kernel_line`, `inverse_transport`. RG `clearedSection_frobenius`, `reesMatrix_det_isUnit`, `rees_factorization`, `reesLatticeEquiv` | Matrix identity including zeros, exact torsion values, global section on any affinoid exhaustion of the open disk, analytic extension in the modified basis, and the local Rees-modification `LinearEquiv` at every noncentral torsion point | Abstract rigid-analytic sheaf-theoretic bundle language |
| Theorem 7.1, orbit integrality | O `transformed`, `Block.radial`, `Block.divided`. R `Q_limit`, `R_regular`, `necessary`, `integral_orbit`. Z `integral_iff` | Radial calculation, quotient series and both directions of the parameter criterion for arbitrary good denominators. V `orbit_horizontal` and `block_unit` cover the block algebra for a supplied permutation | Constructing the quotient orbit and specializing integrality simultaneously remain open |
| Theorem 7.3, crystalline comparison | E `models`, `even_twist`, `odd_twist`, `tate_basis`, `frobenius_transport`. W `schwarzian3`, `schwarzian4`, `schwarzian6`. TI `toShort_eq`, `scale_shortForm`, `disc_identity`, `isomorphic_of_equal_j_and_c6_square`, `connection_V0_match` | Weierstrass invariants, cleared Schwarzian identities, formal square-root lifting including at 2, explicit `WeierstrassCurve.VariableChange` isomorphism over $L$ from matching $j \notin \{0,1728\}$ and square $c_6$-ratio, $V_0$-frame Gauss–Manin connection matching, matrix calculations. TLog `comparison` computes the formal log of the normalized Tate ratio. LL `tate` proves convergence coefficient by coefficient given the scalar limit. U `affine` and `lattice` check the asymptotic and basis arguments under explicit inputs | Modular inversion and Tate uniformization, Néron extension over $A$, crystalline cohomology and Asakura–Miyatani Theorem 5.6 (not available in Mathlib v4.36.0) |
| Proposition A.1, solid coefficients | U `solid_obstruction` | Scaling and shift contradiction on the product of integers | Deriving the extension, precomposition and separation properties from solidity |
| Proposition A.2, twistor | U `parity` | Incompatible rank-two Laurent transition matrices for (1,1) and even degrees | Passage from holomorphic bundles to these charts, degree-two pullback, Birkhoff–Grothendieck and real descent |
| Proposition A.3, centralizer | P `centralizer`, `centralizer_legendre` | Impossibility for arbitrary rational two-by-two matrices with characteristic polynomials $X^2+3$ vs.\ $X^2+2X+5$ (Legendre fiber $E_{-1}$) and $X^2+2X+3$ vs.\ $X^2+4X+5$ | Identification of those polynomials with point counts, and the usual choice of a basis for abstract vector spaces |

## Reading the proofs

* N works over a field with ab = q. For each nonnegative i, the three
  powers or products q^(i+1), aq^i and bq^i must differ from one.
  The coefficient recurrences give both columns without introducing
  a differentiable family of auxiliary solutions. The determinant
  calculation uses invariance under rescaling. The Frobenius proof
  uses the actual substitution x ↦ x^p and a second set of parameters.
  The scalar sign in the paper is omitted throughout these matrices.
* Y proves that the upper right entry after the V basis changes equals
  the recursive scalar formula. M checks that V and its inverse, also
  after substitution, preserve finite radial limits. This proves an
  equivalence for all entries of the original matrix. It does not
  assert a Laurent expansion for arbitrary continuous c.
* G uses u = s − 1 locally in the proof, while the paper uses u = q − 1.
  The noncentral estimates are in the s coordinate. At the center,
  the product of the two arithmetic progressions divided by the two
  scaled factorials defines the classical coefficients directly.
  At indices p^k the norm of each normalized progression is at least
  1/D. This suffices for sharpness, without an exact valuation formula.
  D uses polynomial approximation in the norm on field points. That
  norm alone need not control the Gauss norm over a fixed field.
* TLog works in characteristic zero with a normalized formal unit.
  LL differentiates the finite logarithm sums. Multiplying the derivative
  by the full unit leaves a geometric remainder that tends to zero
  coefficientwise. The degree-zero limit remains a scalar hypothesis.
  This covers residue characteristic two under the same norm bound.
  U assumes the fractional linear relation and the leading asymptotic
  in the cusp calculation. Its lattice theorem assumes a connection
  vector, a unit slope and a normalized pairing in a fixed integral
  frame. Neither assertion constructs a geometric cohomology group.

* R and Z handle actual rational functions via `Presents P Q f`. This
  says that P equals Q times f on the open complex unit disk. The
  predicate `Den` allows arbitrary finite products of positive-index
  cyclotomic polynomials, with repetitions. `cross` proves that two
  presentations agree after cross multiplication. The test in
  `criterion` is divisibility of the shifted numerator by the shifted
  denominator in the integral power series ring. Its other side is
  existence of finite radial limits, including at 1.
* For sufficiency, even the weaker limit of (1−r) times the fraction
  being zero forces cancellation. For necessity, `red_cyc` and
  `no_constant` show that a shifted prime-power cyclotomic polynomial
  cannot divide a nonzero integer. Applying an algebraic equation
  with nonzero constant term to the numerator value forces polynomial
  divisibility. This avoids any assumption about evaluation of
  arbitrary formal series at a p-adic root.
* `actual_Q` identifies the recursive quotient by multiplication with
  the period. `remove_factor` cancels the shared block polynomial.
  `integral_iff` tests every presentation of every coefficient in the
  new coordinate. Its necessity proof uses just the coefficient of
  degree p. The parameter t is the positive representative satisfying
  mt congruent to h modulo D, with m equal to p here.

* O takes s equal to r times a primitive root and proves the real radial limit
  as r tends to 1 from below. The block condition is mt congruent to h modulo D
  with positive representatives. The factors for D−h use D−t. The proof
  constructs the common linear bound before applying the uniform series test.
* I and F work over a complete ultrametric field of characteristic zero
  with normalized p-adic norm on p. For analytic c the coordinate
  $u w(u)=\log(1+u)$ turns the local recursion into dilation by p.
  The linear term is resonant. Dividing the other coefficients by
  $1-p^n/p$ gives an analytic germ. Iteration extends it to the disk.
  The slope at zero fixes the ambiguity by a multiple of the logarithm.
  The series follows by telescoping. Two divided differences give a
  uniform geometric bound on its tail. These proofs use Mathlib's
  `AnalyticOnNhd` on field points. Local analyticity alone does not
  imply a single convergent power series on every closed subdisk.
* W computes derivatives of the numerator and denominator polynomials
  over the integers. E uses Mathlib's Weierstrass invariants and solves
  the lifting equation by coefficient recursion over any commutative
  ring with the specified unit. Its matrix result takes the logarithm
  identity as a premise. It does not construct crystalline cohomology.
* In H use s equal to the primitive root, r equal to its (D−1)st
  power, and q equal to its Dth power. Coprimality supplies primitivity
  of q. The first zero is indexed by n equal to j₀−1. Its bound
  n+1 < m gives n ≤ m−2. The proof sums the polynomial over the
  orbit to isolate its constant term. A nonzero fixed vector and
  determinant one then give the trace and nilpotence directly.
* In L the subring test contains the integral power series, inverse x
  and inverses of series whose constant coefficient survives at the
  chosen root. The proof works in any fraction field of the actual
  Laurent-coefficient series ring. The theorem about undoing a gauge
  accepts any regularity subring of the ambient field.
* In P the numerator is defined recursively without division at a
  torsion point. Only its last term evaluates h, at the end of the
  orbit. The boundary theorem separately takes the continued matrix
  equation and the initial frame as hypotheses. It makes no claim
  that Lean constructed the rigid-analytic function.
* The stronger two-point proof uses the upper right entry at the
  primitive root to force the upper right entry of T(1) to vanish.
  Invertibility forces the lower right entry to be nonzero. The
  equation at 1 then forces gamma to vanish.

**Correction resolved in the current manuscript.** Proposition 5.5(2)
requires nonzero gamma for the foreign pole (now included in the
current `paper/main.tex` alongside the shift-free `two_point` proof of
Theorem 6.3(2)). At gamma zero the displayed potential and both shears
vanish while commutation and native regularity continue to hold. The
Lean theorem `foreign_nonzero` includes this hypothesis.

PARI/GP experiments are independent numerical or symbolic evidence.
No PARI/GP output was imported as a proof.
