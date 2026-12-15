import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace PaperProofs
abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
variable {R : Type*} [CommRing R]

def U (a : R) : M R := !![1,a;0,1]
def diag (d : R) : M R := !![1,0;0,d]
def K (d c : R) : M R := !![1,d*c;0,d]
def qnum (p : ℕ) (q : R) := ∑ i ∈ Finset.range p, q ^ i

theorem qnum_zero {p : ℕ} {q : R} [IsDomain R]
    (hq : IsPrimitiveRoot q p) (hp : 1 < p) : qnum p q = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hq.ne_one hp))
  simp [qnum, geom_sum_mul, hq.pow_eq_one]

def A0 (p c : R) : M R := !![p,0;p*c,1]
def A1 (p c b half : R) : M R :=
  !![p*(p-1)*half,0;p*(p-1)*half*c+p*b,0]

theorem jet_solution (p c h : R) :
    p • (A0 p c * !![h,0;0,0]) =
      !![h,0;0,0] * A0 p c + A1 p c (c*h) h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0,A1,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Ring form, with 2 invertible (in particular at odd primes). -/
theorem jet_iff [IsDomain R] [CharZero R] (p : ℕ) (hp : 1 < p)
    (c b h : R) (_half : 2*h=1) :
    (∃ B : M R, (p:R) • (A0 (p:R) c * B) = B * A0 (p:R) c + A1 (p:R) c b h) ↔ b=c*h := by
  refine ⟨?_, fun he => by subst b; exact ⟨_, jet_solution (p:R) c h⟩⟩
  rintro ⟨B,hB⟩
  have E := fun i j => congrArg (fun T : M R => T i j) hB
  have e01 := E 0 1
  have e00 := E 0 0
  have e11 := E 1 1
  have e10 := E 1 0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] at e01 e00 e11 e10
  simp [A0,A1] at e01 e00 e11 e10
  have hp0 : (p:R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show p ≠ 1 by omega))
  have hp2 : (p:R)^2-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show p^2 ≠ 1 by nlinarith))
  have z : B 0 1 = 0 := by
    apply mul_left_cancel₀ hp2
    linear_combination e01
  rw [z] at e00 e11
  have w : B 1 1 = 0 := by
    apply mul_left_cancel₀ hp1
    linear_combination e11
  have a : B 0 0 = h := by
    apply mul_left_cancel₀ (mul_ne_zero hp0 hp1)
    linear_combination e00
  rw [a,w] at e10
  apply mul_left_cancel₀ hp0
  linear_combination -e10

theorem conjugate_entry (d g : R) :
    (U (-g) * diag d * U g) 0 1 = (1-d)*g := by
  simp [U,diag,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem filtered_failure [IsDomain R] {p : ℕ} {z g : R} (hp : 1 < p)
    (hz : IsPrimitiveRoot z p) (hg : g ≠ 0) :
    ¬ qnum p z ∣ (U (-g) * diag (qnum p z) * U g) 0 1 := by
  simp [conjugate_entry,qnum_zero hz hp,hg]

theorem padic_jet (p : ℕ) [hp : Fact p.Prime] (ho : Odd p) (c b : ℤ_[p]) :
    ∃ h : ℤ_[p], 2*h=1 ∧
    ((∃ B : M ℤ_[p], (p:ℤ_[p]) • (A0 (p:ℤ_[p]) c * B) =
      B * A0 (p:ℤ_[p]) c + A1 (p:ℤ_[p]) c b h) ↔ b=c*h) := by
  have t : IsUnit ((2:ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ho.coprime_two_right)
  norm_num at t
  obtain ⟨h,hh⟩ := isUnit_iff_dvd_one.mp t
  exact ⟨h,hh.symm,jet_iff p hp.out.one_lt c b h hh.symm⟩

open Polynomial in
theorem polynomial_failure [IsDomain R] {p : ℕ} (hp : 1<p) {g : R} (hg : g≠0) :
    ¬ qnum p (X : R[X]) ∣ (1-qnum p X)*C g := by
  intro e
  have t : qnum p (X : R[X]) ∣ C g := by
    simpa [sub_mul] using dvd_add e (dvd_mul_right (qnum p X) (C g))
  have h := Polynomial.natDegree_le_of_dvd t (by simpa using hg)
  have he := geom_sum_mul (X : R[X]) p
  have b : (qnum p (X : R[X])*(X-1)).natDegree ≤ (qnum p (X : R[X])).natDegree + (X-1 : R[X]).natDegree := Polynomial.natDegree_mul_le
  have t' : (X^p-1 : R[X]).natDegree = p := by simpa using (natDegree_X_pow_sub_C (n:=p) (1:R))
  change qnum p (X : R[X]) * _ = _ at he
  rw [he,t'] at b
  have hx : (X-1 : R[X]).natDegree=1 := by simpa using (natDegree_X_sub_C (1:R))
  rw [hx] at b
  rw [natDegree_C] at h
  omega

end PaperProofs
