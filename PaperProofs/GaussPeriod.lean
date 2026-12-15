import PaperProofs.RestrictedPeriod
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
namespace PaperProofs.GaussPeriod
open Finset IsUltrametricDist RestrictedPeriod InitialDisk
variable {K A : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra K A]
  [CompleteSpace A] {u : A} {p D h : ℕ}

def bracket (u : A) (n : ℕ) := ∑ i ∈ range n, (1+u)^i

variable [IsDomain A]

omit [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsDomain A] in
theorem step (u : A) (n : ℕ) : u * bracket u n = (1+u)^n-1 := by
  simpa [bracket] using mul_geom_sum (1+u) n

omit [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] in
theorem expand (u : A) (n : ℕ) :
    bracket u n = ∑ i ∈ range n, u^i * (n.choose (i+1) : A) := by
  by_cases hu : u = 0
  · subst u
    cases n with
    | zero => simp [bracket]
    | succ n => rw [sum_range_succ']; simp [bracket]
  apply mul_left_cancel₀ hu
  rw [step,add_comm,add_pow,sum_range_succ',mul_sum]
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,add_sub_cancel_right]
  apply sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc]

omit [CompleteSpace A] in
theorem small (hp : p.Prime) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:A)‖)
    {n : ℕ} (hn : 0 < n) (he : n = p ∨ ‖(n:A)‖ = 1) :
    ‖bracket u n - n‖ < ‖(n:A)‖ := by
  rw [expand]
  conv_lhs => arg 1; lhs; arg 1; rw [show n = n-1+1 by omega]
  rw [sum_range_succ']
  simp only [zero_add,pow_zero,one_mul,Nat.choose_one_right,add_sub_cancel_right]
  rcases he with rfl | he
  · refine lt_of_le_of_lt (b := max (‖u‖^(n-1)) (‖u‖ * ‖(n:A)‖)) ?_
      (max_lt hs (mul_lt_of_lt_one_left (lt_of_le_of_lt (by positivity) hs) hu))
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    have hi' := mem_range.mp hi
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (_root_.norm_pow_le _ _) (norm_nonneg _)).trans
    by_cases h : i+1+1 = n
    · apply le_max_of_le_left
      rw [show i+1 = n-1 by omega]
      exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)
    · apply le_max_of_le_right
      obtain ⟨a,ha⟩ := hp.dvd_choose_self (by omega : i+1+1 ≠ 0) (by omega)
      rw [ha,Nat.cast_mul]
      exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) hu.le (by omega))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)))
        (by positivity) (by positivity)
  · rw [he]
    refine lt_of_le_of_lt ?_ hu
    apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_natCast_le_one _ _)).trans ((_root_.norm_pow_le _ _).trans
        (pow_le_of_le_one (norm_nonneg _) hu.le (by omega))))

omit [CompleteSpace A] in
theorem close (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) {n : ℕ} (hn : 0 < n) :
    ‖bracket u n - n‖ < ‖(n:K)‖ := by
  have E (m : ℕ) : ‖(m:A)‖ = ‖(m:K)‖ := by rw [← norm_algebraMap' A,map_natCast]
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    have H {j : ℕ} := small hp hu (hs.trans_eq (E p).symm) (n:=j)
    by_cases hd : p ∣ n
    · let v := (1+u)^p-1
      have ha := (H hp.pos (.inl rfl)).trans_eq (E p)
      have hb : ‖bracket u p‖ ≤ ‖(p:K)‖ := by
        simpa [E] using (norm_add_le_max (bracket u p-p) (p:A)).trans (max_le ha.le (E p).le)
      have hv : ‖v‖ ≤ ‖u‖ := by
        rw [show v = _ from (step u p).symm]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb.trans hK.le))
      let m := n / p
      have hm : p*m = n := Nat.mul_div_cancel' hd
      have hm' : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have Hm := ih m (Nat.div_lt_self hn hp.one_lt) (hv.trans_lt hu)
        ((pow_le_pow_left₀ (norm_nonneg _) hv _).trans_lt hs) hm'
      have split : bracket u n = bracket u p * bracket v m := by
        by_cases h : u = 0
        · simp [bracket,v,h,← Nat.cast_mul,hm]
        apply mul_left_cancel₀ h
        rw [← mul_assoc,step,step,← show v = (1+u)^p-1 from rfl,step]
        simp [v,← pow_mul,hm]
      rw [split,← hm,Nat.cast_mul,Nat.cast_mul,norm_mul]
      rw [show bracket u p * bracket v m - (p:A)*m =
          bracket u p * (bracket v m - m) + (bracket u p-p)*m by ring]
      apply (norm_add_le_max _ _).trans_lt
      exact max_lt ((norm_mul_le _ _).trans_lt
        ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left Hm (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)))))
        ((norm_mul_le _ _).trans_lt (by rw [E m]; exact mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm'.ne'))))
    · exact (H hn (.inr ((E n).trans (unitCast hp hK hd)))).trans_eq (E n)

theorem estimates (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) {n : ℕ} (hn : 0 < n) :
    IsUnit (bracket u n) ∧ ‖bracket u n‖ ≤ ‖(n:K)‖ ∧
    ‖Ring.inverse (bracket u n)‖ ≤ ‖(n:K)‖⁻¹ := by
  have H := close hp hK hu hs hn
  have E : ‖(n:A)‖ = ‖(n:K)‖ := by rw [← norm_algebraMap' A,map_natCast]
  let b := algebraMap K A (n:K)⁻¹
  have hn' : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb : (n:A)*b = 1 := by
    unfold b
    rw [← map_natCast (algebraMap K A),← map_mul,mul_inv_cancel₀ hn',map_one]
  have hbn : ‖b‖ = ‖(n:K)‖⁻¹ := by rw [show b = _ from rfl,norm_algebraMap',norm_inv]
  let t := ((n:A)-bracket u n)*b
  have ht : ‖t‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    rw [norm_sub_rev,hbn,← div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr hn')]
    exact H
  let z := (↑(Units.oneSub t ht)⁻¹ : A)
  have hz : (1-t)*z = 1 := (Units.oneSub t ht).mul_inv
  have hz' : ‖z‖ ≤ 1 := by
    by_contra! h
    have e : z = 1+t*z := by linear_combination hz
    exact (lt_irrefl ‖z‖) ((congrArg norm e).trans_lt ((norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [norm_one]) ((norm_mul_le _ _).trans_lt
        (mul_lt_of_lt_one_left (by linarith) ht)))))
  have hi : bracket u n * (b*z) = 1 := by
    rw [← mul_assoc,show bracket u n * b = 1-t by unfold t; rw [sub_mul,hb,sub_sub_cancel],hz]
  have U : IsUnit (bracket u n) := ⟨⟨_,b*z,hi,(mul_comm _ _).trans hi⟩,rfl⟩
  refine ⟨U,?_,?_⟩
  · simpa using (norm_add_le_max (bracket u n-n) (n:A)).trans (max_le H.le E.le)
  · rw [show Ring.inverse (bracket u n) = b*z from
      U.mul_right_inj.mp ((Ring.mul_inverse_cancel _ U).trans hi.symm)]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz').trans_eq hbn)

def rising (u : A) (D h n : ℕ) :=
  ∏ i ∈ range n, bracket u (h+D*i) * Ring.inverse (bracket u (D*(i+1)))

def frac (u : A) (D n : ℕ) :=
  -(bracket u D * (1+u)^n * Ring.inverse (bracket u n))

def correction (u : A) (D h n : ℕ) :=
  ∑ i ∈ range n, (2 * frac u D (D*(i+1)) - frac u D (h+D*i) - frac u D (D-h+D*i))

def entry (u : A) (D h n : ℕ) : Matrix (Fin 2) (Fin 2) A :=
  let a := rising u D h n * rising u D (D-h) n
  let b := a * correction u D h n
  let q := (1+u)^D
  let m := ∑ i ∈ range n, q^i
  !![a,b;m*a,m*b+q^n*a]

theorem rising_bound (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hc : p.Coprime D) (hh : 0 < h) (hd : 0 < D)
    (n : ℕ) : ‖rising u D h n‖ ≤ 1 := by
  apply (Finset.norm_prod_le _ _).trans
  refine le_trans (b := ∏ i ∈ range n, ‖(↑(h+D*i:ℕ):K)‖ * ‖(↑(D*(i+1):ℕ):K)‖⁻¹) ?_ ?_
  · apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact (norm_mul_le _ _).trans (mul_le_mul
      (estimates hp hK hu hs (show 0 < h+D*i by omega)).2.1
      (estimates hp hK hu hs (Nat.mul_pos hd (Nat.succ_pos i))).2.2 (norm_nonneg _) (norm_nonneg _))
  · rw [prod_mul_distrib,prod_inv_distrib,← norm_prod,← norm_prod,← Nat.cast_prod,← Nat.cast_prod,
      prod_mul_distrib,prod_const,card_range,prod_range_add_one_eq_factorial,Nat.cast_mul,
      Nat.cast_pow,norm_mul,norm_pow,unitCast hp hK (hp.coprime_iff_not_dvd.mp hc),one_pow,one_mul,
      ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (progression hK hc hp.pos h n) (norm_nonneg _)

omit [CompleteSpace A] [IsDomain A] [IsUltrametricDist A] in
theorem pow_bound {a : A} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a^n‖ ≤ 1 :=
  (_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ha)

theorem correction_bound (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (n : ℕ) : ‖correction u D h n‖ ≤ (D:ℝ)*n := by
  have H (j : ℕ) (hj : 0 < j) (hj' : j ≤ D*n) : ‖frac u D j‖ ≤ (D:ℝ)*n := by
    have H₁ := (estimates hp hK hu hs (hh.trans hd)).2.1.trans (norm_natCast_le_one _ _)
    have H₂ := pow_bound ((norm_add_le_max (1:A) u).trans (max_le norm_one.le hu.le)) j
    rw [frac,norm_neg]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) H₁).trans H₂))).trans
    exact (estimates hp hK hu hs hj).2.2.trans ((inverse_integer hp hK hnorm j hj).trans
      (by exact_mod_cast hj'))
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  have he := Nat.mul_le_mul_left D (mem_range.mp hi)
  rw [Nat.mul_succ] at he
  have sub {a b : A} (ha : ‖a‖ ≤ (D:ℝ)*n) (hb : ‖b‖ ≤ (D:ℝ)*n) : ‖a-b‖ ≤ (D:ℝ)*n := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
  apply sub
  · apply sub
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (by simpa using norm_natCast_le_one A 2)).trans
        (H _ (Nat.mul_pos (by omega) (by omega)) (by rw [Nat.mul_succ]; omega)))
    · exact H _ (by omega) (by omega)
  · exact H _ (by omega) (by omega)

theorem bound (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) (n : ℕ) (i j : Fin 2) :
    ‖entry u D h n i j‖ ≤ ((D:ℝ)+1)*(1+n) := by
  let a := rising u D h n * rising u D (D-h) n
  let q := (1+u)^D
  have H := rising_bound hp hK hu hs hc hh (hh.trans hd) n
  have H' := rising_bound hp hK hu hs hc (Nat.sub_pos_of_lt hd) (hh.trans hd) n
  have ha : ‖a‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) H).trans H')
  have hb : ‖a * correction u D h n‖ ≤ (D:ℝ)*n := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (correction_bound hp hK hu hs hnorm hh hd n))
  have hq : ‖q‖ ≤ 1 := pow_bound ((norm_add_le_max _ _).trans (max_le norm_one.le hu.le)) _
  have hm : ‖∑ k ∈ range n, q^k‖ ≤ 1 :=
    norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => pow_bound hq k
  have h₁ : (1:ℝ) ≤ ((D:ℝ)+1)*(1+n) := by nlinarith
  have h₂ : (D:ℝ)*n ≤ ((D:ℝ)+1)*(1+n) := by nlinarith
  fin_cases i <;> fin_cases j
  · exact ha.trans h₁
  · exact hb.trans h₂
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans (ha.trans h₁))
  · exact (norm_add_le_max _ _).trans (max_le
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans (hb.trans h₂)))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_bound hq n)).trans
        (ha.trans h₁))))

theorem normal (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) {x : A} (hx : ‖x‖ < 1) (i j : Fin 2) :
    Summable (fun n => entry u D h n i j * x^n) := by
  apply Summable.of_norm_bounded (Analytic.linearMajorant ((D:ℝ)+1) ‖x‖ (norm_nonneg _) hx)
  intro n
  exact (norm_mul_le _ _).trans (mul_le_mul (bound hp hK hu hs hnorm hh hd hc n i j)
    (_root_.norm_pow_le _ _) (norm_nonneg _) (by positivity))

end PaperProofs.GaussPeriod
