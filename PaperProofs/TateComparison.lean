import PaperProofs.ShiraiJet
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section
namespace PaperProofs.Tate
open PowerSeries WeierstrassCurve
variable {R : Type*} [CommRing R]

def cubic (x : R) : WeierstrassCurve R := ⟨3,0,x,0,0⟩
def quartic (x : R) : WeierstrassCurve R := ⟨0,2,0,x,0⟩
def sextic (x : R) : WeierstrassCurve R := ⟨0,0,0,-3,2-4*x⟩

/-- Cleared j-numerators, discriminants and twisted negative c₆ invariants. -/
theorem models (x : R) :
    (cubic x).Δ = 27*x^3*(1-x) ∧ (cubic x).c₄^3 = 27*(27*(9-8*x)^3) ∧
    -(cubic x).c₆ = 27^2+4*x*(-243+54*x) ∧
    (quartic x).Δ = 64*x^2*(1-x) ∧ (quartic x).c₄^3 = 64*(64*(4-3*x)^3) ∧
    -(quartic x).c₆ * 2^3 = 64^2-4608*x ∧
    (sextic x).Δ = 6912*x*(1-x) ∧ (sextic x).c₄^3 = 6912*432 ∧
    -(sextic x).c₆ * 3^3 = 216^2*(1-2*x) := by
  simp only [cubic,quartic,sextic,Δ,c₄,c₆,b₂,b₄,b₆,b₈]
  repeat' apply And.intro
  all_goals ring

def liftCoeff (a : Rˣ) (f : PowerSeries R) : ℕ → R
  | 0 => ↑a⁻¹ * coeff 0 f
  | n+1 => ↑a⁻¹ * (coeff (n+1) f - ∑ i ∈ (Finset.range (n+1)).attach,
      liftCoeff a f i.val * liftCoeff a f (n-i.val))
termination_by n => n
decreasing_by
  · exact Finset.mem_range.mp i.property
  · omega

theorem quadratic_lift (a : Rˣ) (f : PowerSeries R) :
    ∃ z : PowerSeries R, C (a:R) * z + X * (z*z) = f := by
  refine ⟨PowerSeries.mk (liftCoeff a f),?_⟩
  ext n
  rw [map_add,coeff_C_mul,coeff_mk]
  cases n with
  | zero => simp [liftCoeff,← mul_assoc]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    rw [liftCoeff,← mul_assoc,Units.mul_inv,one_mul]
    rw [Finset.sum_attach (Finset.range (n+1))
      (fun i => liftCoeff a f i * liftCoeff a f (n-i))]
    ring

theorem odd_root (a : R) (ha : IsUnit (2*a)) (f : PowerSeries R) :
    ∃ y : PowerSeries R, y^2 = (C a)^2 + X*f ∧ constantCoeff y = a := by
  obtain ⟨z,hz⟩ := quadratic_lift ha.unit f
  rw [IsUnit.unit_spec,map_mul,map_ofNat] at hz
  refine ⟨C a + X*z,?_,by simp⟩
  rw [← hz]
  ring

/-- The extra factor four makes lifting work even over the 2-adic integers. -/
theorem even_root (ha : IsUnit (27:R)) (f : PowerSeries R) :
    ∃ y : PowerSeries R, y^2 = 729 + 4*X*f ∧ constantCoeff y = 27 := by
  obtain ⟨z,hz⟩ := quadratic_lift ha.unit f
  rw [IsUnit.unit_spec,map_ofNat] at hz
  refine ⟨27 + 2*X*z,?_,by rw [map_add,map_ofNat]; simp⟩
  rw [← hz]
  ring

/-- The factor 4 persists in the quotient by the Tate series. -/
theorem even_twist (ha : IsUnit (27:R)) (a b : PowerSeries R)
    (hu : IsUnit (1 + 4*X*b)) :
    ∃ y : PowerSeries R, y^2 * (1 + 4*X*b) = 729 + 4*X*a ∧ constantCoeff y = 27 := by
  obtain ⟨y,hy,hc⟩ := even_root ha ((a - 729*b)*↑hu.unit⁻¹)
  refine ⟨y,?_,hc⟩
  have he : (↑hu.unit⁻¹ : PowerSeries R) * (1 + 4*X*b) = 1 := hu.unit.inv_mul
  rw [hy]
  linear_combination 4*X*(a-729*b)*he

theorem odd_twist (a : R) (ha : IsUnit (2*a)) (b c : PowerSeries R)
    (hu : IsUnit (1 + X*c)) :
    ∃ y : PowerSeries R, y^2 * (1 + X*c) = C a ^ 2 + X*b ∧ constantCoeff y = a := by
  obtain ⟨y,hy,hc⟩ := odd_root a ha ((b - C a ^ 2*c)*↑hu.unit⁻¹)
  refine ⟨y,?_,hc⟩
  have he : (↑hu.unit⁻¹ : PowerSeries R) * (1 + X*c) = 1 := hu.unit.inv_mul
  rw [hy]
  linear_combination X*(b-C a ^ 2*c)*he

/-- All entries are ring elements, so this also applies to the whole
series at once. The geometric comparison supplies the logarithm L. -/
theorem tate_basis (p w L c J Jσ θJ : R)
    (hL : L = w*(p*c+p*J-Jσ)) :
    let B : M R := !![-w,0;0,1]
    let φ : M R := !![1,-L;0,p]
    let conn : M R := !![0,w*(1+θJ);0,0]
    φ * B = B * (U J * K p c * U (-Jσ)) ∧
    conn * B = B * !![0,-(1+θJ);0,0] ∧
    B.det = -w := by
  subst L
  dsimp only
  refine ⟨?_,?_,by simp [Matrix.det_fin_two]⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U,K]
    ring

theorem frobenius_transport (V Vσ : M R) (p c J Jσ : R) :
    (V * U J) * K p c * U (-Jσ) =
      V * !![1,p*c+p*J-Jσ;0,p] ∧
    (Vσ * U Jσ) * U (-Jσ) = Vσ := by
  have h : U J * K p c * U (-Jσ) = !![1,p*c+p*J-Jσ;0,p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U,K]
    ring
  have hh : U Jσ * U (-Jσ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U]
  rw [← h,mul_assoc Vσ,hh,mul_one]
  simp only [mul_assoc,and_self]

end PaperProofs.Tate
