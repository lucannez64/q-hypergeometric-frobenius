import PaperProofs.TateComparison
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace PaperProofs.TateIsomorphism
open WeierstrassCurve

/-- Explicit `VariableChange` putting any Weierstrass curve over a field of characteristic `0`
into its canonical short Weierstrass form `Y² = X³ - (c₄/48) X - (c₆/864)`. -/
def toShortChange {F : Type*} [Field F] (W : WeierstrassCurve F) : VariableChange F where
  u := 1
  r := -(W.a₂ + W.a₁ ^ 2 / 4) / 3
  s := -W.a₁ / 2
  t := -(W.a₃ - (W.a₂ + W.a₁ ^ 2 / 4) / 3 * W.a₁) / 2

def shortForm {F : Type*} [Field F] (c₄ c₆ : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -c₄ / 48, -c₆ / 864⟩

theorem toShort_eq {F : Type*} [Field F] [CharZero F] (W : WeierstrassCurve F) :
    toShortChange W • W = shortForm W.c₄ W.c₆ := by
  rw [variableChange_def]
  ext <;> simp only [toShortChange, shortForm, inv_one, Units.val_one,
    c₄, c₆, b₂, b₄, b₆] <;> ring

/-- Scaling a short Weierstrass curve by `u ∈ Fˣ` multiplies `c₄` by `u⁻⁴` and `c₆` by `u⁻⁶`. -/
theorem scale_shortForm {F : Type*} [Field F] (u : Fˣ) (c₄ c₆ : F) :
    (VariableChange.mk u 0 0 0) • shortForm c₄ c₆ =
      shortForm ((u⁻¹ : Fˣ) ^ 4 * c₄) ((u⁻¹ : Fˣ) ^ 6 * c₆) := by
  rw [variableChange_def]
  ext <;> simp only [shortForm] <;> ring

/-- Standard discriminant identity `1728 Δ = c₄³ - c₆²` over any commutative ring. -/
theorem disc_identity {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := by
  simp only [Δ, c₄, c₆, b₂, b₄, b₆, b₈]
  ring

/-- Step 2 of Theorem 7.3 (Split elliptic models): over a field `F` of characteristic `0`,
if two elliptic curves `W₁, W₂` have equal `j`-invariant (expressed cleared as
`W₁.c₄³ * W₂.Δ = W₂.c₄³ * W₁.Δ`), `c₄, c₆ ≠ 0`, and `W₁.c₆ = y² * W₂.c₆` for some `y ∈ Fˣ`
(supplied for `D = 3, 4, 6` by `Tate.odd_twist` and `Tate.even_twist`), then there is an
explicit `C : VariableChange F` such that `C • W₂ = W₁`. -/
theorem isomorphic_of_equal_j_and_c6_square {F : Type*} [Field F] [CharZero F]
    (W₁ W₂ : WeierstrassCurve F)
    (hc4₁ : W₁.c₄ ≠ 0) (hc4₂ : W₂.c₄ ≠ 0) (hc6₂ : W₂.c₆ ≠ 0)
    (hj : W₁.c₄ ^ 3 * W₂.Δ = W₂.c₄ ^ 3 * W₁.Δ)
    {y : F} (hy : y ≠ 0) (hc6 : W₁.c₆ = y ^ 2 * W₂.c₆) :
    ∃ C : VariableChange F, C • W₂ = W₁ := by
  have hrel : W₁.c₄ ^ 3 * W₂.c₆ ^ 2 = W₂.c₄ ^ 3 * W₁.c₆ ^ 2 := by
    have h1 := disc_identity W₁
    have h2 := disc_identity W₂
    have hmul : W₁.c₄ ^ 3 * (1728 * W₂.Δ) = W₂.c₄ ^ 3 * (1728 * W₁.Δ) := by
      linear_combination 1728 * hj
    rw [h1, h2] at hmul
    linear_combination -hmul
  have hc4_cube : W₁.c₄ ^ 3 = y ^ 4 * W₂.c₄ ^ 3 := by
    rw [hc6] at hrel
    have hsq : W₂.c₆ ^ 2 ≠ 0 := pow_ne_zero 2 hc6₂
    apply mul_right_cancel₀ hsq
    linear_combination hrel
  have hu_ne : y * W₂.c₄ / W₁.c₄ ≠ 0 := div_ne_zero (mul_ne_zero hy hc4₂) hc4₁
  let u : Fˣ := Units.mk0 (y * W₂.c₄ / W₁.c₄) hu_ne
  have hu_inv : ((u⁻¹ : Fˣ) : F) = W₁.c₄ / (y * W₂.c₄) := by
    rw [Units.val_inv_eq_inv_val]
    simp [u]
  have hu3 : ((u⁻¹ : Fˣ) : F) ^ 3 = y := by
    rw [hu_inv]
    have hden : (y * W₂.c₄) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hy hc4₂)
    rw [div_pow, div_eq_iff hden]
    linear_combination hc4_cube
  have hu4 : ((u⁻¹ : Fˣ) : F) ^ 4 * W₂.c₄ = W₁.c₄ := by
    calc
      ((u⁻¹ : Fˣ) : F) ^ 4 * W₂.c₄
          = ((u⁻¹ : Fˣ) : F) ^ 3 * ((u⁻¹ : Fˣ) : F) * W₂.c₄ := by ring
      _ = y * (W₁.c₄ / (y * W₂.c₄)) * W₂.c₄ := by rw [hu3, hu_inv]
      _ = W₁.c₄ := by field_simp
  have hu6 : ((u⁻¹ : Fˣ) : F) ^ 6 * W₂.c₆ = W₁.c₆ := by
    calc
      ((u⁻¹ : Fˣ) : F) ^ 6 * W₂.c₆
          = (((u⁻¹ : Fˣ) : F) ^ 3) ^ 2 * W₂.c₆ := by ring
      _ = y ^ 2 * W₂.c₆ := by rw [hu3]
      _ = W₁.c₆ := hc6.symm
  let C : VariableChange F := (toShortChange W₁)⁻¹ * VariableChange.mk u 0 0 0 * toShortChange W₂
  refine ⟨C, ?_⟩
  change ((toShortChange W₁)⁻¹ * VariableChange.mk u 0 0 0 * toShortChange W₂) • W₂ = W₁
  rw [mul_smul, mul_smul, toShort_eq W₂, scale_shortForm u W₂.c₄ W₂.c₆, hu4, hu6,
    ← toShort_eq W₁, inv_smul_smul]

/-- Step 4 of Theorem 7.3 (Gauss–Manin connection matching in the `V₀`-frame):
for any commutative ring `R`, given a fundamental factorization `N₀ = V₀ * U(J)` with `V₀`
invertible and `θ`-derivative `θV₀` satisfying the gauge equation
`Ω₀ * V₀ - θV₀ = V₀ * (-(1 + θJ) E₁₂)` (equivalently `V₀⁻¹ (Ω₀ V₀ - θV₀) = -(1 + θJ) E₁₂`),
conjugating by the basis change `B = diag(-w, 1)` produces the Tate connection matrix
`!![0, w * (1 + θJ); 0, 0]` of `Tate.tate_basis` and preserves the Hodge line. -/
theorem connection_V0_match {R : Type*} [CommRing R]
    (V₀ θV₀ Ω₀ : Matrix (Fin 2) (Fin 2) R) (w θJ : R)
    (hV : IsUnit V₀.det)
    (hGM : Ω₀ * V₀ - θV₀ = V₀ * !![0, -(1 + θJ); 0, 0]) :
    let B : Matrix (Fin 2) (Fin 2) R := !![-w, 0; 0, 1]
    V₀⁻¹ * (Ω₀ * V₀ - θV₀) = !![0, -(1 + θJ); 0, 0] ∧
    !![0, w * (1 + θJ); 0, 0] * B = B * (V₀⁻¹ * (Ω₀ * V₀ - θV₀)) := by
  have hconj : V₀⁻¹ * (Ω₀ * V₀ - θV₀) = !![0, -(1 + θJ); 0, 0] := by
    rw [hGM, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul]
  refine ⟨hconj, ?_⟩
  rw [hconj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

end PaperProofs.TateIsomorphism
