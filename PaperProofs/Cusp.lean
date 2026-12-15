import PaperProofs.TateComparison
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.ContinuousMonoidHom

noncomputable section
namespace PaperProofs.Cusp
open Filter Topology

theorem affine {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → ℂ}
    {a b c d w k : ℂ} (hw : w ≠ 0) (hdet : a*d-b*c ≠ 0)
    (hf : Tendsto (fun i => ‖f i‖) l atTop)
    (hg : Tendsto (fun i => g i - w*f i) l (𝓝 k))
    (he : ∀ᶠ i in l, g i * (c*f i+d) = a*f i+b) :
    c = 0 ∧ a = w*d ∧ b = k*d ∧ ∀ᶠ i in l, g i = w*f i+k := by
  have hn : ∀ᶠ i in l, f i ≠ 0 := (hf.eventually (eventually_gt_atTop 0)).mono
    (fun _ hi => norm_pos_iff.mp hi)
  have hi : Tendsto (fun i => (f i)⁻¹) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simp only [norm_inv]; exact hf.inv_tendsto_atTop)
  have hh : Tendsto (fun i => g i * (f i)⁻¹) l (𝓝 w) := by
    have H := (hg.mul hi).add_const w
    rw [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [hn] with i h
    simp [sub_mul,h]
  have hc : w*c = 0 := by
    have H := hh.mul ((hi.const_mul d).const_add c)
    have H' := ((hi.const_mul b).const_add a).mul hi
    simp only [mul_zero,add_zero] at H H'
    apply tendsto_nhds_unique H
    apply H'.congr'
    filter_upwards [hn,he] with i h he'

    field_simp
    linear_combination -he'
  have hc' := (mul_eq_zero.mp hc).resolve_left hw
  subst c
  simp only [zero_mul,zero_add] at he
  have ha : a = w*d := by
    have H := (hi.const_mul b).const_add a
    rw [mul_zero,add_zero] at H
    apply tendsto_nhds_unique H
    apply (hh.mul_const d).congr'
    filter_upwards [hn,he] with i h he'

    field_simp
    linear_combination he'
  subst a
  have hb : b = k*d := by
    apply tendsto_nhds_unique (show Tendsto (fun _ : ι => b) l (𝓝 b) from tendsto_const_nhds)
    apply (hg.mul_const d).congr'
    filter_upwards [he] with i he'

    linear_combination he'
  have hd : d ≠ 0 := by intro h; simp [h] at hdet
  refine ⟨rfl,rfl,hb,?_⟩
  filter_upwards [he] with i hi'
  apply mul_right_cancel₀ hd
  linear_combination hi' + hb

section
variable {R : Type*} [Ring R]
abbrev Seq := ℕ → ℤ
def e (n : ℕ) : Seq := fun i => if i = n then 1 else 0
def shift : ContinuousAddMonoidHom Seq Seq where
  toFun x := fun i => Nat.casesOn i 0 (fun j => x j)
  map_zero' := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i
    · exact continuous_const
    · exact continuous_apply _

def scale : ContinuousAddMonoidHom Seq Seq where
  toFun x := fun i => 2^i * x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]
  continuous_toFun := by fun_prop

/-- Only the extension and separation tests on a convergent sequence are used.
The predicate distinguishes the admissible morphisms on underlying groups. -/

theorem solid_obstruction (ρ : ℝ →+* R) (admissible : (Seq →+ R) → Prop)
    (extn : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
      ∃ ψ : Seq →+ R, admissible ψ ∧ ∀ n, ψ (e n) = ρ (x n))
    (pre : ∀ ψ, admissible ψ → ∀ u : ContinuousAddMonoidHom Seq Seq,
      admissible (ψ.comp u.toAddMonoidHom))
    (sep : ∀ φ ψ, admissible φ → admissible ψ → (∀ n, φ (e n) = ψ (e n)) → φ = ψ) :
    (1:R) = 0 := by
  obtain ⟨φ,hφ,hval⟩ := extn _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))
  let ψ := φ.comp scale.toAddMonoidHom
  have ha : admissible ψ := pre φ hφ scale
  have he (n : ℕ) : ψ (e n) = 1 := by
    have H : scale (e n) = (2^n : ℕ) • e n := by
      funext i
      change (2:ℤ)^i * e n i = (2^n : ℕ) • e n i
      by_cases hi : i = n <;> simp [e,hi]
    change φ (scale (e n)) = _
    rw [H,map_nsmul,hval,nsmul_eq_mul,← map_natCast ρ,← map_mul]
    simp
  have hshift : ψ.comp shift.toAddMonoidHom = ψ := by
    apply sep _ _ (pre ψ ha shift) ha
    intro n
    have E : shift (e n) = e (n+1) := by
      funext i
      cases i with
      | zero => change (0:ℤ) = e (n+1) 0; simp [e]
      | succ i => change e n i = e (n+1) (i+1); simp [e]
    change ψ (shift (e n)) = _
    rw [E,he,he]
  let w : Seq := fun _ => 1
  have H' : e 0 + shift w = w := by
    funext i
    change e 0 i + shift w i = w i
    cases i with
    | zero => change (1:ℤ)+0 = 1; simp
    | succ i => change (0:ℤ)+1 = 1; simp
  have h := congrArg ψ H'
  rw [map_add,he,show ψ (shift w) = ψ w from DFunLike.congr_fun hshift w] at h
  exact add_right_cancel (h.trans (zero_add _).symm)
end
open LaurentPolynomial
abbrev Laurent := LaurentPolynomial ℂ

theorem separation (x y : Laurent) (hx : ∀ i < 0, x.coeff i = 0)
    (hy : ∀ i > 0, y.coeff i = 0) {a b : ℤ} (hab : b < a)
    (he : x*T a = T b*y) : x = 0 := by
  apply LaurentPolynomial.ext
  intro i
  by_cases hi : i < 0
  · simpa using hx i hi
  rw [T_mul] at he
  have E := congrArg (fun z : Laurent => z.coeff (i+a)) he
  simp only [T,AddMonoidAlgebra.coeff_mul_single_apply,mul_one] at E
  simpa [hy (i+a+ -b) (by omega)] using E

theorem parity (a : Fin 2 → ℤ) (P Q R S : M Laurent)
    (hP : ∀ i j n, n < 0 → (P i j).coeff n = 0)
    (hR : ∀ i j n, n < 0 → (R i j).coeff n = 0)
    (hQ : ∀ i j n, 0 < n → (Q i j).coeff n = 0)
    (hS : ∀ i j n, 0 < n → (S i j).coeff n = 0)
    (hp : R*P = 1) (hq : Q*S = 1) :
    P * Matrix.diagonal (fun i => T (2*a i)) ≠
      Matrix.diagonal (fun _ => T 1) * Q := by
  intro he
  have he' : R * Matrix.diagonal (fun _ => T 1) =
      Matrix.diagonal (fun i => T (2*a i)) * S := by
    have H := congrArg (fun B => R*B*S) he
    simpa only [← Matrix.mul_assoc,hp,Matrix.one_mul,Matrix.mul_assoc (R*_),hq,
      Matrix.mul_one] using H.symm
  have H := congrArg (fun A : M Laurent => A 0 0) hp
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq] at H
  rcases lt_or_ge 1 (2*a 0) with h|h
  · have Hz (i : Fin 2) : P i 0 = 0 := by
      apply separation _ (Q i 0) (hP i 0) (hQ i 0) h
      simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul] using
        congrArg (fun A : M Laurent => A i 0) he
    simp [Hz] at H
  · have Hz (i : Fin 2) : R 0 i = 0 := by
      apply separation _ (S 0 i) (hR 0 i) (hS 0 i) (by omega : 2*a 0 < 1)
      simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul] using
        congrArg (fun A : M Laurent => A 0 i) he'
    simp [Hz] at H

section
variable {A L : Type*} [CommRing A] [Field L]

/-- Recover the integral second vector from the connection and the pairing.
The basis of the ambient integral lattice is fixed before mapping into L. -/
theorem lattice (ι : A →+* L) (inj : Function.Injective ι) (ω v : Fin 2 → A)
    (η : Fin 2 → L) (s : Aˣ) (hv : ∀ i, ι (v i) = ι s * η i)
    (pair : ι (ω 0) * η 1 - ι (ω 1) * η 0 = 1) :
    ∃ B : M A, IsUnit B ∧ (∀ i, B i 0 = ω i) ∧ (∀ i, ι (B i 1) = η i) := by
  let e (i : Fin 2) := (↑s⁻¹:A) * v i
  have E (i : Fin 2) : ι (e i) = η i := by
    unfold e
    rw [map_mul,hv,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  let B : M A := !![ω 0,e 0;ω 1,e 1]
  have H : B.det = 1 := by
    apply inj
    simpa [B,Matrix.det_fin_two,E,mul_comm (η 0)] using pair
  refine ⟨B,(Matrix.isUnit_iff_isUnit_det _).mpr (by rw [H]; exact isUnit_one),?_,?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [B,E]
end

end PaperProofs.Cusp
