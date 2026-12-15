import PaperProofs.CommutingShears
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Order.Filter.Finite

namespace PaperProofs
open PowerSeries
variable {F : Type*} [Field F]

theorem constant_intertwiner {q : F} (p : ℕ) (hq : ∀ n : ℕ, 0<n → q^n≠1)
    (T : M (PowerSeries F))
    (h : T.map (rescale q) = U (C (q-1)) * T * U (C (-(q^p-1)))) :
    ∃ a b : F, T = !![C a,C b;0,C (qnum p q*a)] := by
  let t (n : ℕ) := T.map (coeff n)
  have e (i j : Fin 2) (n : ℕ) := congrArg (fun S : M (PowerSeries F) => coeff n (S i j)) h
  have E (n : ℕ) :
      q^n * t n 1 0 = t n 1 0 ∧
      q^n * t n 0 0 = t n 0 0+(q-1)*t n 1 0 ∧
      q^n * t n 1 1 = t n 1 0 * (-(q^p-1))+t n 1 1 ∧
      q^n * t n 0 1 = (t n 0 0+(q-1)*t n 1 0)* (-(q^p-1))+
        (t n 0 1+(q-1)*t n 1 1) := by
    have a := e 1 0 n
    have b := e 0 0 n
    have c := e 1 1 n
    have d := e 0 1 n
    simp only [Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two] at a b c d
    simp [U,coeff_rescale,coeff_C_mul,coeff_mul_C,-map_sub,-map_neg,-neg_sub] at a b c d
    simp [t,-neg_sub]
    exact ⟨a,b,c,d⟩
  have van (n : ℕ) (hn : n≠0) : t n=0 := by
    obtain ⟨a,b,c,d⟩ := E n
    have z (y : F) (hy : q^n*y=y) : y=0 := by
      exact (mul_eq_zero.mp (show (q^n-1)*y=0 by linear_combination hy)).resolve_left
        (sub_ne_zero.mpr (hq n (by omega)))
    have u := z _ a
    have v := z (t n 0 0) (by simpa [u] using b)
    have w := z (t n 1 1) (by simpa [u] using c)
    have r := z (t n 0 1) (by simpa [u,v,w] using d)
    ext i j; fin_cases i <;> fin_cases j <;> simp [u,v,w,r]
  obtain ⟨_,b,_,d⟩ := E 0
  have hq1 : q-1≠0 := sub_ne_zero.mpr (by simpa using hq 1 (by decide))
  have u : t 0 1 0=0 := by
    apply mul_left_cancel₀ hq1
    linear_combination -b
  rw [u] at d
  have w : t 0 1 1=qnum p q*t 0 0 0 := by
    apply mul_left_cancel₀ hq1
    rw [← mul_assoc, qnum,mul_geom_sum]
    linear_combination -d
  refine ⟨t 0 0 0,t 0 0 1,?_⟩
  ext i j n
  change t n i j = _
  by_cases hn : n=0
  · subst n
    fin_cases i <;> fin_cases j <;> simp [u,w,coeff_C]
  · rw [van n hn]
    fin_cases i <;> fin_cases j <;> simp [coeff_C,hn]

theorem simultaneous {R : Type*} [CommRing R] (N N' Nq : (M R)ˣ)
    (A : M R) (q d e : R) (h : A * N = Nq.val * U (q-1)) :
    N.inv * (N.val * (e • diag d) * N'.inv) * N'.val = e • diag d ∧
    Nq.inv * A * N.val = U (q-1) := by
  constructor
  · simp [mul_assoc]
  · rw [mul_assoc,h,← mul_assoc,Units.inv_val,one_mul]

open LaurentPolynomial
abbrev Base := PowerSeries (LaurentPolynomial ℚ)

theorem finite_exception [CharZero F] (f : Base) (hf : f ≠ 0) :
    ∃ S : Set F, S.Finite ∧ ∀ z : Fˣ, z.val ∉ S →
      LaurentPolynomial.eval₂ (algebraMap ℚ F) z (constantCoeff f.divXPowOrder) ≠ 0 ∧
      f = PowerSeries.X ^ f.order.toNat * f.divXPowOrder := by
  let b := constantCoeff f.divXPowOrder
  have hb : b ≠ 0 := by rw [show b = _ from constantCoeff_divXPowOrder]; exact coeff_order hf
  obtain ⟨n,P,e⟩ := b.exists_T_pow
  have hP : P ≠ 0 := by
    intro h
    apply hb
    have t := congrArg (fun y : LaurentPolynomial ℚ => y*T (-(n:ℤ))) e
    rw [h,map_zero,zero_mul,mul_assoc,← T_add,add_neg_cancel,T_zero,mul_one] at t
    exact t.symm
  have hp : P.map (algebraMap ℚ F) ≠ 0 := Polynomial.map_ne_zero hP
  refine ⟨_,Polynomial.finite_setOfPred_isRoot hp,?_⟩
  intro z hz
  refine ⟨?_,X_pow_order_mul_divXPowOrder.symm⟩
  intro bad
  apply hz
  change LaurentPolynomial.eval₂ (algebraMap ℚ F) z b = 0 at bad
  change (P.map (algebraMap ℚ F)).eval z.val = 0
  rw [Polynomial.eval_map,← LaurentPolynomial.eval₂_toLaurent,e,map_mul,bad,zero_mul]


open Filter

variable [CharZero F] {L : Type*} [Field L] [Algebra Base L] [IsFractionRing Base L]

/-- Every local subring containing the integral series, inverse x, and
inverses of series whose constant term survives at z. -/
def LocalTest (z : Fˣ) (S : Subring L) : Prop :=
  (∀ a : Base, algebraMap Base L a ∈ S) ∧
  (algebraMap Base L PowerSeries.X)⁻¹ ∈ S ∧
  ∀ a : Base, LaurentPolynomial.eval₂ (algebraMap ℚ F) z (constantCoeff a) ≠ 0 →
    (algebraMap Base L a)⁻¹ ∈ S

theorem fraction_regular (y : L) :
    ∀ᶠ n : ℕ in cofinite, ∀ z : Fˣ, IsPrimitiveRoot z.val n →
      ∀ S : Subring L, LocalTest z S → y ∈ S := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=Base) y
  obtain ⟨E,hE,H⟩ := finite_exception (F:=F) b (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have he : ∀ᶠ n : ℕ in cofinite, n ∉ orderOf '' E :=
    (hE.image orderOf).compl_mem_cofinite
  filter_upwards [he] with n hn z hz S hS
  have hz' : z.val ∉ E := fun he' => hn ⟨_,he',hz.eq_orderOf.symm⟩
  obtain ⟨hv,heq⟩ := H z hz'
  rw [div_eq_mul_inv]
  apply S.mul_mem (hS.1 a)
  rw [heq]
  rw [map_mul,map_pow,mul_inv,← inv_pow]
  exact S.mul_mem (S.pow_mem hS.2.1 _) (hS.2.2 _ hv)

theorem matrix_regular (G : M L) :
    ∀ᶠ n : ℕ in cofinite, ∀ z : Fˣ, IsPrimitiveRoot z.val n →
      ∀ S : Subring L, LocalTest z S → ∀ i j, G i j ∈ S := by
  have h : ∀ᶠ n : ℕ in cofinite, ∀ i j, ∀ z : Fˣ, IsPrimitiveRoot z.val n →
      ∀ S : Subring L, LocalTest z S → G i j ∈ S :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => fraction_regular _
  filter_upwards [h] with n hn z hz S hS i j
  exact hn i j z hz S hS

theorem gauge_regular (G : (M L)ˣ) (p : ℕ) :
    ∀ᶠ n : ℕ in cofinite, ∀ z : Fˣ, IsPrimitiveRoot z.val n → p.Coprime n →
      ∀ S T : Subring L, LocalTest z S → LocalTest (z^p) T →
      ∀ i j, G.val i j ∈ S ∧ G.inv i j ∈ S ∧ G.val i j ∈ T ∧ G.inv i j ∈ T := by
  filter_upwards [matrix_regular (F:=F) G.val,matrix_regular (F:=F) G.inv]
    with n a b z hz hp S T hS hT i j
  have ht : IsPrimitiveRoot (z^p).val n := by simpa using hz.pow_of_coprime p hp
  exact ⟨a z hz S hS i j,b z hz S hS i j,a _ ht T hT i j,b _ ht T hT i j⟩

/-- Undo a putative regular gauge in the ring of regular coefficients. -/
theorem pole_persists {E : Type*} [Field E] (S : Subring E)
    (G H : (M E)ˣ) (P : M E) (g : ∀ i j, G.val i j ∈ S)
    (h : ∀ i j, H.inv i j ∈ S) (bad : ¬ ∀ i j, P i j ∈ S) :
    ¬ ∀ i j, (G.inv * P * H.val) i j ∈ S := by
  intro good
  apply bad
  have e : P = G.val * (G.inv * P * H.val) * H.inv := by simp [mul_assoc]
  rw [e]
  generalize G.inv * P * H.val = Y at good ⊢
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact S.add_mem
    (S.mul_mem (S.add_mem (S.mul_mem (g _ _) (good _ _)) (S.mul_mem (g _ _) (good _ _))) (h _ _))
    (S.mul_mem (S.add_mem (S.mul_mem (g _ _) (good _ _)) (S.mul_mem (g _ _) (good _ _))) (h _ _))

end PaperProofs
