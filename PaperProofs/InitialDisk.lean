import PaperProofs.AnalyticLimits
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Initial Frobenius disk, including residue characteristic two.
Coordinates are centered at q = 1. -/
noncomputable section
open Finset IsUltrametricDist
namespace PaperProofs.InitialDisk

variable {K : Type*} [NormedField K] {p : ℕ}

def d (p : ℕ) (u : K) := ∑ i ∈ range p, (1+u)^i

def orbit (p : ℕ) (u : K) (n : ℕ) := (1+u)^(p^n)-1

theorem step (p : ℕ) (u : K) : u*d p u = (1+u)^p-1 := by
  simpa [d] using mul_geom_sum (1+u) p

theorem expansion (p : ℕ) (u : K) :
    d p u = ∑ i ∈ range p, u^i * (p.choose (i+1) : K) := by
  by_cases hu : u = 0
  · subst u
    cases p with
    | zero => simp [d]
    | succ p => rw [sum_range_succ']; simp [d]
  apply mul_left_cancel₀ hu
  rw [step,add_comm,add_pow,sum_range_succ',mul_sum]
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,add_sub_cancel_right]
  apply sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc]

variable [IsUltrametricDist K] {u : K}

theorem norm_d (hp : p.Prime) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) : ‖d p u‖ = ‖(p:K)‖ := by
  have hp0 := hp.pos
  have h := expansion p u
  conv_rhs at h => arg 1; rw [show p = p-1+1 by omega]
  rw [sum_range_succ'] at h
  simp only [zero_add,pow_zero,one_mul,Nat.choose_one_right] at h
  rw [h]
  have lt : ‖∑ i ∈ range (p-1), u^(i+1) * (p.choose (i+1+1) : K)‖ < ‖(p:K)‖ := by
    refine lt_of_le_of_lt (b := max (‖u‖^(p-1)) (‖u‖ * ‖(p:K)‖)) ?_
      (max_lt hs (mul_lt_of_lt_one_left (lt_of_le_of_lt (by positivity) hs) hu))
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow]
    by_cases he : i+1+1 = p
    · apply le_max_of_le_left
      rw [show i+1 = p-1 by omega]
      exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)
    · apply le_max_of_le_right
      obtain ⟨a,ha⟩ := hp.dvd_choose_self (by omega : i+1+1 ≠ 0) (by omega)
      rw [ha,Nat.cast_mul,norm_mul]
      exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) hu.le (by omega))
        (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _))
        (by positivity) (norm_nonneg _)
  rw [norm_add_eq_max_of_norm_ne_norm lt.ne,max_eq_right lt.le]

theorem norm_orbit (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (n : ℕ) : ‖orbit p u n‖ = ‖u‖ * ‖(p:K)‖^n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have h : ‖orbit p u n‖ ≤ ‖u‖ :=
      ih.trans_le (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hK.le))
    have he : orbit p u (n+1) = orbit p u n * d p (orbit p u n) := by
      rw [step,orbit,orbit,pow_succ,pow_mul,add_sub_cancel]
    rw [he,norm_mul,norm_d hp (h.trans_lt hu)
      ((pow_le_pow_left₀ (norm_nonneg _) h _).trans_lt hs),ih,pow_succ,mul_assoc]

theorem unitCast (hp : p.Prime) (hK : ‖(p:K)‖ < 1) {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n:K)‖ = 1 := by
  apply le_antisymm (norm_natCast_le_one _ _)
  by_contra! h
  have he := Nat.gcd_eq_gcd_ab p n
  rw [show Nat.gcd p n = 1 from hp.coprime_iff_not_dvd.mpr hn] at he
  have he' := congrArg (fun z : ℤ => (z:K)) he
  push_cast at he'
  have hu : ‖(p:K)*(p.gcdA n:K) + (n:K)*(p.gcdB n:K)‖ < 1 := by
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one _ _)).trans_lt hK
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one _ _)).trans_lt h
  rw [← he',norm_one] at hu
  exact lt_irrefl _ hu

theorem unit_d (hu : ‖u‖ < 1) (n : ℕ) (hn : ‖(n:K)‖ = 1) : ‖d n u‖ = 1 := by
  cases n with
  | zero => simp at hn
  | succ k =>
    rw [expansion,sum_range_succ']
    simp only [zero_add,pow_zero,one_mul,Nat.choose_one_right]
    have h : ‖∑ i ∈ range k, u^(i+1) * ((k+1).choose (i+1+1):K)‖ < ‖((k+1:ℕ):K)‖ := by
      rw [hn]
      refine lt_of_le_of_lt ?_ hu
      apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro i _
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)).trans
        (pow_le_of_le_one (norm_nonneg _) hu.le (by omega))
    rw [norm_add_eq_max_of_norm_ne_norm h.ne,max_eq_right h.le,hn]

/-- Initial-disk isometry for every exponent, without invoking log or exp. -/
theorem norm_power (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (n : ℕ) :
    ‖(1+u)^n-1‖ = ‖u‖ * ‖(n:K)‖ := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : p ∣ n
    · let v := (1+u)^p-1
      have hv : ‖v‖ = ‖u‖ * ‖(p:K)‖ := by rw [show v = _ from (step p u).symm,norm_mul,norm_d hp hu hs]
      have hv' := hv.trans_le (mul_le_of_le_one_right (norm_nonneg _) hK.le)
      have H := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
        (hv'.trans_lt hu) ((pow_le_pow_left₀ (norm_nonneg _) hv' _).trans_lt hs)
      rw [hv,show 1+v = (1+u)^p by unfold v; ring,← pow_mul,Nat.mul_div_cancel' hd,
        mul_assoc,← norm_mul,← Nat.cast_mul,Nat.mul_div_cancel' hd] at H
      exact H
    · have h := unitCast hp hK hd
      rw [← step,norm_mul,unit_d hu n h,h]

theorem norm_qnum (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (n : ℕ) :
    ‖d n u‖ = ‖(n:K)‖ := by
  by_cases h : u = 0
  · simp [h,d]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr h)
  rw [← norm_mul,step,norm_power hp hK hu hs]

/-- Every zero of a p-power cyclotomic factor is outside the initial disk. -/
theorem no_torsion [CharZero K] (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hn : u ≠ 0) {n : ℕ} (hn' : n ≠ 0) :
    (1+u)^n ≠ 1 := by
  have H := norm_power hp hK hu hs n
  intro he
  rw [he,sub_self,norm_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hn)
    (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hn'))) H.symm

open Filter Topology

omit [IsUltrametricDist K] in
theorem d_mul (a b : ℕ) (u : K) :
    d (a*b) u = d a u * d b ((1+u)^a-1) := by
  by_cases hu : u = 0
  · simp [hu,d]
  apply mul_left_cancel₀ hu
  rw [← mul_assoc,step,step,step,add_sub_cancel,pow_mul]

theorem d_error (p : ℕ) (hu : ‖u‖ ≤ 1) : ‖d p u - (p:K)‖ ≤ ‖u‖ := by
  cases p with
  | zero => simp [d]
  | succ k =>
    rw [expansion,sum_range_succ']
    simp only [zero_add,pow_zero,one_mul,Nat.choose_one_right,add_sub_cancel_right]
    apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)).trans
      (pow_le_of_le_one (norm_nonneg _) hu (by omega))

def approx (p : ℕ) (u : K) (n : ℕ) := d (p^n) u / (p:K)^n
def weight (p : ℕ) (u : K) := limUnder atTop (approx p u)

omit [IsUltrametricDist K] in
theorem split (p k n : ℕ) (u : K) :
    approx p u (n+k) = approx p u k * approx p (orbit p u k) n := by
  unfold approx orbit
  rw [add_comm n,pow_add,pow_add,d_mul,div_mul_div_comm]

variable [CharZero K] [CompleteSpace K]

theorem small_weight (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) :
    Tendsto (approx p u) atTop (𝓝 (weight p u)) ∧ ‖weight p u‖ = 1 := by
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnorm (n : ℕ) : ‖approx p u n‖ = 1 := by
    rw [approx,norm_div,norm_qnum hp hK hu hs,Nat.cast_pow,div_self (norm_ne_zero_iff.mpr
      (pow_ne_zero _ hn))]
  have c : CauchySeq (approx p u) := by
    apply cauchySeq_of_le_geometric _ (‖u‖/‖(p:K)‖) hK
    intro n
    have H := norm_orbit hp hK hu hs n
    have hv := H.trans_le (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hK.le))
    rw [dist_comm,dist_eq_norm,add_comm n 1,split,← mul_sub_one,norm_mul,hnorm,one_mul,
      approx,pow_one,pow_one,div_sub_one hn,norm_div,div_mul_eq_mul_div,← H]
    exact div_le_div_of_nonneg_right (d_error p (hv.trans hu.le)) (norm_nonneg _)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  rw [weight,hx.limUnder_eq]
  exact ⟨hx,tendsto_nhds_unique hx.norm (by simp_rw [hnorm]; exact tendsto_const_nhds)⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem weight_zero (p : ℕ) (hp : p.Prime) : weight p (0:K) = 1 := by
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h : Tendsto (approx p (0:K)) atTop (𝓝 1) := by
    have he (n : ℕ) : approx p (0:K) n = 1 := by simp [approx,d,pow_ne_zero _ hn]
    simp_rw [show approx p (0:K) = fun _ => 1 from funext he]
    exact tendsto_const_nhds
  exact h.limUnder_eq

omit [IsUltrametricDist K] [CharZero K] [CompleteSpace K] in
theorem transport (p k : ℕ) (u : K)
    (hv : Tendsto (approx p (orbit p u k)) atTop (𝓝 (weight p (orbit p u k)))) :
    Tendsto (approx p u) atTop (𝓝 (weight p u)) ∧
      weight p u = approx p u k * weight p (orbit p u k) := by
  have h : Tendsto (approx p u) atTop (𝓝 (approx p u k * weight p (orbit p u k))) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    exact (hv.const_mul _).congr (fun n => (split p k n u).symm)
  exact ⟨by rw [weight,h.limUnder_eq]; exact h,h.limUnder_eq⟩

theorem small_error (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) : ‖weight p u - 1‖ ≤ ‖u‖/‖(p:K)‖ := by
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply le_of_tendsto (((small_weight hp hK hu hs).1.sub_const 1).norm)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => simp [approx,d]; positivity
  | succ n ih =>
    have H := norm_orbit hp hK hu hs n
    have hv := H.trans_le (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hK.le))
    have hnorm : ‖approx p u n‖ = 1 := by
      rw [approx,norm_div,norm_qnum hp hK hu hs,Nat.cast_pow,div_self (norm_ne_zero_iff.mpr
        (pow_ne_zero _ hn))]
    change ‖approx p u (n+1)-1‖ ≤ _
    rw [add_comm n 1,split,show ∀ x y : K, x*y-1 = x*(y-1)+(x-1) by intros;ring]
    apply (norm_add_le_max _ _).trans
    apply max_le _ ih
    rw [norm_mul,hnorm,one_mul,approx,pow_one,pow_one,div_sub_one hn,norm_div]
    exact div_le_div_of_nonneg_right ((d_error p (hv.trans hu.le)).trans hv) (norm_nonneg _)

theorem weight_center (hp : p.Prime) (hK : ‖(p:K)‖ < 1) :
    Tendsto (weight p : K → K) (𝓝 0) (𝓝 1) := by
  have hn := norm_pos_iff.mpr (show (p:K) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:K) (lt_min hn (mul_pos hε hn))] with x hx
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hx
  have hu := hx.1.trans hK
  rw [dist_eq_norm]
  exact (small_error hp hK hu ((pow_le_of_le_one (norm_nonneg _) hu.le
    (by have := hp.one_lt; omega)).trans_lt hx.1)).trans_lt ((div_lt_iff₀ hn).mpr hx.2)

section Disk
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [CharZero F] [CompleteSpace F] {v : F}

theorem weight_limit (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hv : ‖v‖ < 1) :
    Tendsto (approx p v) atTop (𝓝 (weight p v)) ∧
    (weight p v = 0 ↔ v ≠ 0 ∧ ∃ k : ℕ, (1+v)^(p^k) = 1) := by
  have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨k,hk⟩ := Continuation.powerEnters p ‖v‖ ‖(p:F)‖ hF hv (norm_pos_iff.mpr hn)
  have he : ‖orbit p v k‖ < ‖(p:F)‖ := hk v le_rfl
  have hu := he.trans hF
  have hs := small_weight hp hF hu ((pow_le_of_le_one (norm_nonneg _) hu.le
    (by have := hp.one_lt; omega)).trans_lt he)
  obtain ⟨h,h'⟩ := transport p k v hs.1
  refine ⟨h,?_,?_⟩
  · intro h0
    have hn' : v ≠ 0 := by
      intro hx
      rw [hx,weight_zero p hp] at h0
      exact one_ne_zero h0
    rw [h',mul_eq_zero] at h0
    have hw : weight p (orbit p v k) ≠ 0 := by
      intro hx
      simpa [hx] using hs.2
    have he' := h0.resolve_right hw
    rw [approx,div_eq_zero_iff] at he'
    refine ⟨hn',k,sub_eq_zero.mp ?_⟩
    rw [← step,he'.resolve_right (pow_ne_zero _ hn),mul_zero]
  · rintro ⟨hv',j,hj⟩
    have h0 := step (p^j) v
    rw [hj,sub_self] at h0
    have hd := (mul_eq_zero.mp h0).resolve_left hv'
    apply tendsto_nhds_unique h
    apply (tendsto_add_atTop_iff_nat j).mp
    have e (i : ℕ) : approx p v (i+j) = 0 := by
      rw [split,approx,hd,zero_div,zero_mul]
    simpa only [e] using (tendsto_const_nhds (x := (0:F)) (f := atTop (α := ℕ)))

theorem weight_shift (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hv : ‖v‖ < 1) :
    weight p v = d p v / (p:F) * weight p ((1+v)^p-1) := by
  have H := Continuation.powerContraction p ‖v‖ hv v le_rfl
  have ht := H.trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
    (max_le hF.le hv.le)).trans_lt hv)
  have he : orbit p v 1 = (1+v)^p-1 := by simp [orbit]
  have hw := (weight_limit hp hF ht).1
  rw [← he] at hw
  simpa only [approx,pow_one,he] using (transport p 1 v hw).2

theorem translate (hp : p.Prime) (hF : ‖(p:F)‖ < 1) {x z : F}
    (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) (k : ℕ)
    (he : (1+x)^(p^k) = (1+z)^(p^k)) :
    x * weight p x = z * weight p z := by
  apply tendsto_nhds_unique_of_eventuallyEq (((weight_limit hp hF hx).1).const_mul x)
    (((weight_limit hp hF hz).1).const_mul z)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [approx,← mul_div_assoc,step,pow_add,pow_mul,he]

/-- At each noncentral zero the slope of the cleared factor is nonzero.
The variable v is ζ-1, so the slope is 1/((ζ-1)ζ). -/
theorem simple_zero (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hv : ‖v‖ < 1)
    (hw : weight p v = 0) :
    Tendsto (fun x => (weight p x - weight p v)/(x-v)) (𝓝[≠] v)
      (𝓝 (1/(v*(1+v)))) ∧ 1/(v*(1+v)) ≠ 0 := by
  obtain ⟨hn,k,hk⟩ := (weight_limit hp hF hv).2.mp hw
  have hu : 1+v ≠ 0 := by
    intro he
    rw [he,zero_pow (pow_ne_zero _ hp.ne_zero)] at hk
    exact zero_ne_one hk
  let z := fun x : F => (x-v)/(1+v)
  have hz : Tendsto z (𝓝[≠] v) (𝓝 0) := by
    have hc : Continuous z := by unfold z; fun_prop
    simpa [z] using hc.continuousWithinAt (x := v) (s := {v}ᶜ) |>.tendsto
  have hi : Tendsto (fun x : F => x) (𝓝[≠] v) (𝓝 v) := nhdsWithin_le_nhds
  refine ⟨?_,div_ne_zero one_ne_zero (mul_ne_zero hn hu)⟩
  refine (((weight_center hp hF).comp hz).div (hi.mul_const (1+v)) (mul_ne_zero hn hu)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,hi.eventually (isOpen_ne.mem_nhds hn),
    hi.norm.eventually (gt_mem_nhds hv),
    hz.norm.eventually (gt_mem_nhds (show ‖(0:F)‖ < 1 by simp))] with x hx hx0 hx1 hz1
  have he : (1+x)^(p^k) = (1+z x)^(p^k) := by
    have e : 1+x = (1+z x)*(1+v) := by unfold z; field_simp; ring
    rw [e,mul_pow,hk,mul_one]
  have H := translate hp hF hx1 hz1 k he
  change x * weight p x = (x-v)/(1+v) * weight p (z x) at H
  have hn' : x-v ≠ 0 := sub_ne_zero.mpr hx
  have hx' : x ≠ 0 := hx0
  change weight p (z x)/(x*(1+v)) = _
  rw [hw,sub_zero]
  field_simp at H ⊢
  linear_combination -H

omit [CompleteSpace F] [CharZero F] in
theorem inverse_integer (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (n : ℕ) (hn : 0 < n) :
    ‖(n:F)‖⁻¹ ≤ (n:ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · have hq := ih (n/p) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)
      conv => lhs; rw [← Nat.mul_div_cancel' hd,Nat.cast_mul,norm_mul,hnorm,mul_inv,inv_inv]
      exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)).trans_eq (by
        rw [← Nat.cast_mul,Nat.mul_div_cancel' hd])
    · rw [unitCast hp hF hd,inv_one]
      exact_mod_cast hn

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem choose_limit (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => (((p^n-1).choose j : ℕ):F)) atTop (𝓝 ((-1:F)^j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : (j:F)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have H := (ih.mul ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hF).sub_const
      ((j:F)+1))).div_const ((j:F)+1)
    rw [zero_sub,mul_neg,neg_div,mul_div_cancel_right₀ _ hn] at H
    rw [pow_succ,mul_neg_one]
    refine H.congr' ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
      (eventually_ge_atTop (j+1))] with n he
    have he' : j+1 ≤ p^n := he
    have e := congrArg (fun a : ℕ => (a:F)) (Nat.choose_succ_right_eq (p^n-1) j)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show j ≤ p^n-1 by omega),
      Nat.cast_sub (show 1 ≤ p^n by omega),Nat.cast_pow] at e
    apply (div_eq_iff hn).mpr
    rw [e]
    ring

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem approx_series (hp : p.Prime) (v : F) (n : ℕ) :
    approx p v n = ∑' j : ℕ, (((p^n-1).choose j : ℕ):F) / ((j:F)+1) * v^j := by
  have hn := pow_pos hp.pos n
  have hpn := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero : (p:F) ≠ 0)
  rw [approx,expansion,div_eq_mul_inv,sum_mul,tsum_eq_sum (s := range (p^n))]
  · apply sum_congr rfl
    intro j _
    have hj : (j:F)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have e := Nat.add_one_mul_choose_eq (p^n-1) j
    rw [Nat.sub_add_cancel hn] at e
    have h := congrArg (fun a : ℕ => (a:F)) e
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
    field_simp
    linear_combination -(v^j)*h
  · intro j hj
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : p^n-1 < j),Nat.cast_zero,zero_div,zero_mul]

def logSeries (v : F) := ∑' j : ℕ, (-1:F)^j / ((j:F)+1) * v^j

theorem weight_series (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (hv : ‖v‖ < 1) :
    weight p v = logSeries v := by
  apply tendsto_nhds_unique (weight_limit hp hF hv).1
  unfold logSeries
  simp_rw [show approx p v = _ from funext (approx_series hp v)]
  apply tendsto_tsum_of_dominated_convergence (Analytic.linearMajorant 1 ‖v‖ (norm_nonneg _) hv)
  · intro j
    exact ((choose_limit hp hF j).div_const _).mul_const _
  · apply Eventually.of_forall
    intro n j
    rw [norm_mul,norm_div,norm_pow,one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_eq_mul_inv]
    apply (mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)).trans
    simpa [add_comm] using inverse_integer hp hF hnorm (j+1) (Nat.succ_pos j)

open Filter Topology FormalMultilinearSeries in
omit [CharZero F] [CompleteSpace F] in
theorem weight_radius (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (x : F) (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0:F) (ofScalars F (fun j => (-1:F)^j / ((j:F)+1))).radius := by
  obtain ⟨r,hxr,hr⟩ := exists_between (show ‖x‖ < 1 from hx)
  let c (j : ℕ) := (-1:F)^j / ((j:F)+1)
  let R : NNReal := ⟨r,(norm_nonneg _).trans hxr.le⟩
  have H : (R : ENNReal) ≤ (ofScalars F c).radius := by
    apply le_radius_of_summable
    apply (Analytic.linearMajorant 1 r R.property hr).of_nonneg_of_le
      (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg R.property j))
    intro j
    rw [ofScalars_norm,one_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg R.property j)
    simp only [c,norm_div,norm_pow,norm_neg,norm_one,one_pow,one_div]
    simpa [add_comm] using inverse_integer hp hF hnorm (j+1) (Nat.succ_pos j)
  rw [Metric.mem_eball,edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < R from hxr)) H

open FormalMultilinearSeries in
theorem weight_analytic (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) :
    AnalyticOnNhd F (weight p) {x : F | ‖x‖ < 1} := by
  intro x hx
  let c (j : ℕ) := (-1:F)^j / ((j:F)+1)
  have he := weight_radius hp hF hnorm x hx
  have ha : AnalyticAt F (ofScalarsSum c) x := FormalMultilinearSeries.analyticOnNhd _ he
  refine ha.congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < 1 from hx))]
    with v hv
  rw [weight_series hp hF hnorm hv,ofScalarsSum_eq_tsum]
  rfl

def sigma (p : ℕ) (u : F) := (1+u)^p-1
def coord (p : ℕ) (u : F) := u * weight p u

theorem coord_shift (hp : p.Prime) (hF : ‖(p:F)‖ < 1) {u : F} (hu : ‖u‖ < 1) :
    coord p (sigma p u) = (p:F) * coord p u := by
  have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [coord,coord,weight_shift hp hF hu,sigma,← step]
  field_simp

end Disk
end PaperProofs.InitialDisk

namespace PaperProofs.InitialDisk
open Filter Topology FormalMultilinearSeries
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [CharZero F] [CompleteSpace F] {a : F}

/- Solve the cleared equation in the logarithmic coordinate. Only the linear
coefficient is resonant. The division in higher degrees preserves norms. -/
omit [CharZero F] in
theorem linear_solution (ha : ‖a‖ < 1) (ha0 : a ≠ 0) {g : F → F}
    (hg : AnalyticAt F g 0) (hd : deriv g 0 = 0) :
    ∃ H : F → F, AnalyticAt F H 0 ∧ ∀ᶠ z in 𝓝 0, H z = g z + H (a*z)/a := by
  obtain ⟨P,hP⟩ := hg
  let Q : FormalMultilinearSeries F F F := fun n => (1-a^n/a)⁻¹ • P n
  have hn (n : ℕ) (h : 2 ≤ n) : ‖1-a^n/a‖ = 1 := by
    have H : ‖a^n/a‖ < 1 := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),pow_succ,mul_div_cancel_right₀ _ ha0,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ha (by omega)
    rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg,norm_one]; exact H.ne'),
      norm_one,norm_neg,max_eq_left H.le]
  have hr : 0 < Q.radius := by
    obtain ⟨r,hr,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.radius_pos
    obtain ⟨C,_,hc⟩ := P.norm_mul_pow_le_of_lt_radius hlt
    refine hr.trans_le (Q.le_radius_of_eventually_le C ?_)
    filter_upwards [eventually_ge_atTop 2] with n h
    simpa [Q,norm_smul,norm_inv,hn n h] using hc n
  have hQ := (Q.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  refine ⟨Q.sum,hQ.analyticAt,?_⟩
  have ht : Tendsto (fun z : F => a*z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:F)) (𝓝 0)).const_mul a
  filter_upwards [hP.eventually_hasSum,hQ.eventually_hasSum,
    ht.eventually hQ.eventually_hasSum] with z hp hq hq'
  simp only [zero_add] at hp hq hq'
  apply hq.unique
  refine (hp.add (hq'.div_const a)).congr_fun ?_
  intro n
  simp only [Q,_root_.smul_apply]
  simp only [apply_eq_pow_smul_coeff,smul_eq_mul,mul_pow]
  by_cases he : n = 1
  · subst n
    have hz : P.coeff 1 = 0 := hP.deriv.symm.trans hd
    simp [hz]
  have hne : 1-a^n/a ≠ 0 := by
    by_cases h0 : n = 0
    · rw [h0,pow_zero]
      exact sub_ne_zero.mpr (fun h => by
        have H := (eq_div_iff ha0).mp h
        rw [one_mul] at H
        rw [H,norm_one] at ha
        exact lt_irrefl _ ha)
    · exact norm_ne_zero_iff.mp (by rw [hn n (by omega)]; exact one_ne_zero)
  have H : a - a^n ≠ 0 := by
    intro he'
    apply hne
    rw [← sub_eq_zero.mp he',div_self ha0,sub_self]
  field_simp
  ring

variable {p : ℕ}

theorem weight_jet (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) :
    HasDerivAt (weight p : F → F) (-1/2) 0 := by
  let c (j : ℕ) := (-1:F)^j / ((j:F)+1)
  have he := weight_radius hp hF hnorm (0:F) (by simp)
  rw [Metric.mem_eball,edist_self] at he
  have H := ((ofScalars F c).hasFPowerSeriesOnBall he).hasFPowerSeriesAt.hasDerivAt
  have h : HasDerivAt (ofScalarsSum c) (-1/2) (0:F) := by
    convert H using 1 <;> try rfl
    simp [c,one_add_one_eq_two]
  apply h.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
    (by simp : ‖(0:F)‖ < 1))] with v hv
  rw [weight_series hp hF hnorm hv,ofScalarsSum_eq_tsum]
  rfl

theorem local_cleared (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (c : F → F)
    (hc : AnalyticAt F c 0) (hj : deriv c 0 = c 0/2) :
    ∃ B : F → F, AnalyticAt F B 0 ∧
      ∀ᶠ u in 𝓝 0, B u = weight p u * c u + B (sigma p u) / (p:F) := by
  have hw := weight_analytic hp hF hnorm 0 (by simp)
  have hy : AnalyticAt F (coord p) (0:F) := analyticAt_id.fun_mul hw
  have hy0 : coord p (0:F) = 0 := by simp [coord]
  have hy' : deriv (coord p) (0:F) ≠ 0 := by
    have H := ((hasDerivAt_id' (0:F)).mul (weight_jet hp hF hnorm)).deriv
    change deriv (coord p) (0:F) = _ at H
    rw [H,weight_zero p hp]
    simp
  let R := hy.hasStrictDerivAt.localInverse _ _ _ hy'
  have ha : AnalyticAt F R 0 := hy0 ▸ hy.analyticAt_localInverse hy'
  have hleft : ∀ᶠ x in 𝓝 (0:F), R (coord p x) = x :=
    hy.hasStrictDerivAt.eventually_left_inverse hy'
  have hR : R 0 = 0 := by simpa [hy0] using hleft.self_of_nhds
  let g := fun x => weight p x * c x
  have hg : AnalyticAt F g (R 0) := by rw [hR]; exact hw.fun_mul hc
  have hg' : deriv g (R 0) = 0 := by
    rw [hR]
    have H := ((weight_jet hp hF hnorm).mul hc.differentiableAt.hasDerivAt).deriv
    change deriv g 0 = _ at H
    rw [H,weight_zero p hp,hj]
    ring
  have hgr : deriv (g ∘ R) 0 = 0 := by
    rw [(hg.differentiableAt.hasDerivAt.comp (0:F) ha.differentiableAt.hasDerivAt).deriv,
      hg',zero_mul]
  obtain ⟨H,hH,he⟩ := linear_solution hF (Nat.cast_ne_zero.mpr hp.ne_zero) (hg.comp ha) hgr
  refine ⟨H ∘ coord p,hH.comp_of_eq hy hy0,?_⟩
  have ht := hy.continuousAt.tendsto
  rw [hy0] at ht
  filter_upwards [ht.eventually he,hleft,continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by simp : ‖(0:F)‖ < 1))] with x hx hx' h
  simp only [Function.comp_apply,coord_shift hp hF h,hx,hx',g]

omit [CharZero F] [CompleteSpace F] in
theorem sigma_norm (hF : ‖(p:F)‖ < 1) {u : F} (hu : ‖u‖ < 1) :
    ‖sigma p u‖ ≤ ‖u‖ :=
  (Continuation.powerContraction p ‖u‖ hu u le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) (max_le hF.le hu.le))

theorem global_cleared (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (c : F → F)
    (hc : AnalyticOnNhd F c {u | ‖u‖ < 1}) (hj : deriv c 0 = c 0/2) :
    ∃ B : F → F, AnalyticOnNhd F B {u | ‖u‖ < 1} ∧
      ∀ u, ‖u‖ < 1 → B u = weight p u * c u + B (sigma p u) / (p:F) := by
  obtain ⟨H,hH,he⟩ := local_cleared hp hF hnorm c (hc 0 (by simp)) hj
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (he.and (hH.eventually_analyticAt.and
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:F)‖ < 1)))))
  let U := {u : F | ‖u‖ < 1}
  have hσ : AnalyticOnNhd F (sigma p) U := by
    intro x _
    exact ((analyticAt_const.fun_add analyticAt_id).fun_pow p).fun_sub analyticAt_const
  have hv : Set.MapsTo (sigma p) (Metric.ball (0:F) r) (Metric.ball (0:F) r) := by
    intro u hu
    have H := (hsub hu).2.2
    rw [Metric.mem_ball,dist_zero_right] at hu ⊢
    exact (sigma_norm hF H).trans_lt hu
  have reach (u : F) (hu : u ∈ U) : ∃ n : ℕ, (sigma p)^[n] u ∈ Metric.ball (0:F) r := by
    obtain ⟨n,hn⟩ := Continuation.powerEnters p ‖u‖ r hF hu hr
    have heq (k : ℕ) : (sigma p)^[k] u = (1+u)^(p^k)-1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply',ih,sigma,pow_succ,pow_mul,add_sub_cancel]
    exact ⟨n,by rw [Metric.mem_ball,dist_zero_right,heq]; exact hn u le_rfl⟩
  obtain ⟨B,hB,_,h⟩ := Continuation.extendCleared (sigma p) (fun u => weight p u * c u)
    H (p:F) U (Metric.ball 0 r) (isOpen_lt continuous_norm continuous_const) Metric.isOpen_ball
    (fun _ hu => (sigma_norm hF hu).trans_lt hu) hv hσ
    (fun u hu => (weight_analytic hp hF hnorm u hu).fun_mul (hc u hu))
    (fun _ hu => (hsub hu).2.1) (fun _ hu => (hsub hu).1) reach
  exact ⟨B,hB,h⟩

theorem fibers (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (γ : F) (B c : F → F)
    (hc : c 0 = -(1-1/(p:F))*γ)
    (he : ∀ u, ‖u‖ < 1 → B u = weight p u * c u + B (sigma p u) / (p:F))
    {u : F} (hu : ‖u‖ < 1) (k : ℕ) (hk : (1+u)^(p^k) = 1)
    (hmin : ∀ j < k, (1+u)^(p^j) ≠ 1) :
    B u = -γ / (p:F)^k := by
  have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  induction k generalizing u with
  | zero =>
    simp at hk
    subst u
    have h := he 0 (by simp)
    rw [weight_zero p hp,one_mul,hc,show sigma p (0:F) = 0 by simp [sigma]] at h
    have hp1 : (p:F)-1 ≠ 0 := sub_ne_zero.mpr (by
      intro hx; rw [hx,norm_one] at hF; exact lt_irrefl _ hF)
    rw [pow_zero,div_one]
    apply mul_right_cancel₀ hp1
    field_simp at h
    linear_combination h
  | succ k ih =>
    have h0 := hmin 0 (Nat.succ_pos k)
    simp at h0
    have hw := (weight_limit hp hF hu).2.mpr ⟨h0,k+1,hk⟩
    have ht (i : ℕ) : (1+sigma p u)^(p^i) = (1+u)^(p^(i+1)) := by
      rw [sigma,add_sub_cancel,← pow_mul,pow_succ']
    rw [he u hu,hw,zero_mul,zero_add,ih ((sigma_norm hF hu).trans_lt hu)
      ((ht k).trans hk) (fun j hj => by rw [ht]; exact hmin _ (Nat.succ_lt_succ hj)),
      div_div,pow_succ]

theorem jet_iff (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (c : F → F)
    (hc : AnalyticOnNhd F c {u | ‖u‖ < 1}) :
    (∃ B : F → F, AnalyticOnNhd F B {u | ‖u‖ < 1} ∧
      ∀ u, ‖u‖ < 1 → B u = weight p u * c u + B (sigma p u) / (p:F)) ↔
      deriv c 0 = c 0/2 := by
  refine ⟨?_,global_cleared hp hF hnorm c hc⟩
  rintro ⟨B,hB,he⟩
  have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hσ : HasDerivAt (sigma p) (p:F) (0:F) := by
    unfold sigma
    simpa using ((((hasDerivAt_id' (0:F)).const_add 1).fun_pow p).sub_const 1)
  have h0 := (hB 0 (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt B (deriv B 0) (sigma p 0) := by simpa [sigma] using h0
  have H := ((weight_jet hp hF hnorm).mul
    (hc 0 (by simp)).differentiableAt.hasDerivAt).add ((h1.comp 0 hσ).div_const (p:F))
  have HE : B =ᶠ[𝓝 0] (fun u => weight p u * c u + B (sigma p u) / (p:F)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
      (by simp : ‖(0:F)‖ < 1))] with x hx using he x hx
  have hh := h0.unique (H.congr_of_eventuallyEq HE)
  rw [weight_zero p hp,mul_div_cancel_right₀ _ hn] at hh
  linear_combination -hh

/-- The ambiguity of the global cleared solution is exactly a multiple
of log(1+u), determined by its derivative at the center. -/
theorem homogeneous (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (H : F → F) (hH : DifferentiableAt F H 0)
    (he : ∀ u, ‖u‖ < 1 → H u = H (sigma p u) / (p:F))
    {u : F} (hu : ‖u‖ < 1) :
    H u = deriv H 0 * coord p u := by
  have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h0 := he 0 (by simp)
  rw [show sigma p (0:F) = 0 by simp [sigma],eq_div_iff hn] at h0
  have Hz : H 0 = 0 := by
    have H1 : (p:F)-1 ≠ 0 := sub_ne_zero.mpr (by
      intro hx; rw [hx,norm_one] at hF; exact lt_irrefl _ hF)
    apply mul_right_cancel₀ H1
    rw [mul_sub,h0,mul_one,sub_self,zero_mul]
  have hi (n : ℕ) : H (orbit p u n) = H u * (p:F)^n ∧ ‖orbit p u n‖ < 1 := by
    induction n with
    | zero => simpa [orbit] using hu
    | succ n ih =>
      rw [show orbit p u (n+1) = sigma p (orbit p u n) by
        rw [orbit,sigma,orbit,add_sub_cancel,pow_succ,pow_mul]]
      exact ⟨by rw [← (eq_div_iff hn).mp (he _ ih.2),ih.1,pow_succ,mul_assoc],
        (sigma_norm hF ih.2).trans_lt ih.2⟩
  have heq (n : ℕ) : u * approx p u n = orbit p u n / (p:F)^n := by
    rw [approx,← mul_div_assoc,step,orbit]
  have hL := ((weight_limit hp hF hu).1).const_mul u
  have hlim : Tendsto (orbit p u) atTop (𝓝 0) := by
    have h := hL.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hF)
    rw [mul_zero] at h
    exact h.congr (fun n => by rw [heq,div_mul_cancel₀ _ (pow_ne_zero _ hn)])
  by_cases h : ∃ n, orbit p u n = 0
  · obtain ⟨n,h⟩ := h
    have e := (hi n).1
    rw [h,Hz] at e
    rw [(mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hn),coord]
    by_cases h' : u = 0
    · simp [h']
    rw [(weight_limit hp hF hu).2.mpr ⟨h',n,sub_eq_zero.mp h⟩,mul_zero,mul_zero]
  push Not at h
  have hw : Tendsto (orbit p u) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall h⟩
  have hl := (hH.hasDerivAt.tendsto_slope.comp hw).mul hL
  apply tendsto_nhds_unique (show Tendsto (fun _ : ℕ => H u) atTop (𝓝 (H u)) from tendsto_const_nhds)
  refine hl.congr (fun n => ?_)
  simp only [Function.comp_apply,slope_def_field,Hz,sub_zero,heq,(hi n).1]
  field_simp [h n]

theorem normalized (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹) (γ : F) (c : F → F)
    (hc : AnalyticOnNhd F c {u | ‖u‖ < 1}) (hj : deriv c 0 = c 0/2)
    (hc0 : c 0 = -(1-1/(p:F))*γ) :
    ∃ B : F → F, AnalyticOnNhd F B {u | ‖u‖ < 1} ∧
      (∀ u, ‖u‖ < 1 → B u = weight p u * c u + B (sigma p u) / (p:F)) ∧
      B 0 = -γ ∧ HasDerivAt B (γ/2) 0 ∧
      ∀ A : F → F, HasDerivAt A (γ/2) 0 →
        (∀ u, ‖u‖ < 1 → A u = weight p u * c u + A (sigma p u) / (p:F)) →
        Set.EqOn A B {u | ‖u‖ < 1} := by
  obtain ⟨H,hH,he⟩ := global_cleared hp hF hnorm c hc hj
  let a := γ/2 - deriv H 0
  let B := fun u => H u + a * coord p u
  have hb (u : F) (hu : ‖u‖ < 1) :
      B u = weight p u * c u + B (sigma p u) / (p:F) := by
    have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    unfold B
    rw [he u hu,coord_shift hp hF hu]
    field_simp
    ring
  have hd : HasDerivAt B (γ/2) 0 := by
    have hj' : HasDerivAt (coord p) (1:F) 0 := by
      have hy := ((hasDerivAt_id' (0:F)).mul (weight_jet hp hF hnorm))
      rw [weight_zero p hp,one_mul,zero_mul,add_zero] at hy
      exact hy
    have HH := (hH 0 (by simp)).differentiableAt.hasDerivAt.add (hj'.const_mul a)
    rw [mul_one,show deriv H 0 + a = γ/2 by unfold a; ring] at HH
    exact HH
  refine ⟨B,fun x hx => (hH x hx).fun_add (analyticAt_const.fun_mul
    (analyticAt_id.fun_mul (weight_analytic hp hF hnorm x hx))),hb,?_,hd,?_⟩
  · simpa using fibers hp hF γ B c hc0 hb (u := 0) (by simp) 0 (by simp) (by simp)
  intro A hA hE x hx
  have hd' := hA.sub hd
  have eq (y : F) (hy : ‖y‖ < 1) :
      (A-B) y = (A-B) (sigma p y) / (p:F) := by
    simp only [Pi.sub_apply,hE y hy,hb y hy]
    ring
  have H' := homogeneous hp hF (A-B) hd'.differentiableAt eq hx
  rw [hd'.deriv,sub_self,zero_mul] at H'
  exact sub_eq_zero.mp H'

end PaperProofs.InitialDisk
