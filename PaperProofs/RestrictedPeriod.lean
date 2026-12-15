import PaperProofs.Fundamental
import PaperProofs.InitialDisk
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace PaperProofs.RestrictedPeriod
open InitialDisk IsUltrametricDist Finset Fundamental PowerSeries Filter Topology
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L]
  {p D h : ℕ} {u : L}

theorem congruence (hc : p.Coprime D) (hp : 0 < p) (h n k : ℕ) :
    ∃ b : ℕ, (∏ i ∈ range n, (h+D*i)) ≡ n.factorial * b [MOD p^k] := by
  let _ : NeZero (p^k) := ⟨(pow_pos hp _).ne'⟩
  let d := ZMod.unitOfCoprime D (hc.symm.pow_right k)
  let t := ((↑d⁻¹:ZMod (p^k)) * h).val
  have E : (D:ZMod (p^k)) * t = h := by
    rw [show (D:ZMod (p^k)) = d by rfl]
    unfold t
    rw [ZMod.natCast_zmod_val,← mul_assoc,Units.mul_inv,one_mul]
  refine ⟨D^n * (t+n-1).choose n,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose',Nat.ascFactorial_eq_prod_range]
  simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  rw [← card_range n,← prod_const,card_range,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_add,E]

theorem progression (hF : ‖(p:L)‖ < 1) (hc : p.Coprime D) (hp : 0 < p) (h n : ℕ) :
    ‖(↑(∏ i ∈ range n, (h+D*i) : ℕ) : L)‖ ≤ ‖(n.factorial:L)‖ := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
      (n.factorial:L) ≠ 0)) hF
  obtain ⟨b,hb⟩ := congruence hc hp h n k
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hb
  have H := congrArg (Int.castRingHom L) hz
  simp only [map_sub,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_pow] at H
  have E : ‖(p:L)^k * z‖ ≤ ‖(n.factorial:L)‖ := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (norm_intCast_le_one _ _)).trans hk.le
  rw [← sub_sub_cancel ((n.factorial:L)*b) (↑(∏ i ∈ range n, (h+D*i) : ℕ):L),H]
  rw [sub_eq_add_neg]
  refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact E))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)

omit [CharZero L] in
theorem norm_factor (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:L)‖) (h n : ℕ) :
    ‖∏ i ∈ range n, (1-(1+u)^h*((1+u)^D)^i)‖ =
      ‖u‖^n * ‖(↑(∏ i ∈ range n, (h+D*i) : ℕ) : L)‖ := by
  rw [Nat.cast_prod,norm_prod,norm_prod,← card_range n,← prod_const,card_range,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul,← pow_add,norm_sub_rev,norm_power hp hF hu hs]

theorem period (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:L)‖) (hc : p.Coprime D) (h n : ℕ) :
    ‖term ((1+u)^h) ((1+u)^(D-h)) ((1+u)^D) n‖ ≤ 1 := by
  have E : ‖∏ i ∈ range n, (1-((1+u)^D)^(i+1))‖ =
      ‖u‖^n*‖(n.factorial:L)‖ := by
    have H := norm_factor (D:=D) hp hF hu hs D n
    have K : (∏ i ∈ range n, (D+D*i)) = D^n*n.factorial := by
      simp_rw [show ∀ i : ℕ, D+D*i = D*(i+1) by intro i; ring]
      rw [prod_mul_distrib,prod_const,card_range,prod_range_add_one_eq_factorial]
    rw [K,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,
      unitCast hp hF (hp.coprime_iff_not_dvd.mp hc),one_pow,one_mul] at H
    simpa only [pow_succ'] using H
  have H (t : ℕ) := mul_le_mul_of_nonneg_left (progression hF hc hp.pos t n)
    (pow_nonneg (norm_nonneg u) n)
  rw [term,prod_div_distrib,prod_mul_distrib,prod_pow,norm_div,norm_mul,norm_pow,E,
    norm_factor hp hF hu hs,norm_factor hp hF hu hs,sq]
  exact div_le_one_of_le₀ (mul_le_mul (H h) (H (D-h)) (by positivity) (by positivity))
    (by positivity)

omit [CharZero L] in
theorem norm_fraction (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:L)‖) (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹)
    (h0 : u ≠ 0) (n : ℕ) (hn : 0 < n) :
    ‖((1+u)^D-1)*w ((1+u)^n)‖ ≤ n := by
  have E : ‖1+u‖ = 1 := by
    rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hu.ne'),
      norm_one,max_eq_left hu.le]
  rw [w,norm_mul,norm_div,norm_pow,E,one_pow,norm_sub_rev (1:L),
    norm_power hp hF hu hs,norm_power hp hF hu hs,one_div,mul_inv]
  have h₀ := norm_ne_zero_iff.mpr h0
  rw [mul_mul_mul_comm,mul_inv_cancel₀ h₀,one_mul]
  exact (mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)).trans
    (inverse_integer hp hF hnorm n hn)

omit [CharZero L] in
theorem sub_bound {a b : L} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a-b‖ ≤ C := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

omit [CharZero L] in
theorem harmonic (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:L)‖) (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹)
    (h0 : u ≠ 0) (hh : 0 < h) (hd : h < D) (n : ℕ) :
    ‖harm ((1+u)^h) ((1+u)^(D-h)) ((1+u)^D) n‖ ≤ (D:ℝ) * n := by
  rw [harm,mul_sum]
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  have he := Nat.mul_le_mul_left D (mem_range.mp hi)
  rw [Nat.mul_succ] at he
  have H (j : ℕ) (hj : 0 < j) (hj' : j ≤ D*n) :
      ‖((1+u)^D-1)*w ((1+u)^j)‖ ≤ (D:ℝ)*n :=
    (norm_fraction hp hF hu hs hnorm h0 _ hj).trans (by exact_mod_cast hj')
  rw [mul_sub,mul_sub,mul_left_comm _ (2:L),← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply sub_bound
  · apply sub_bound
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using norm_natCast_le_one L 2)).trans
        (H _ (Nat.mul_pos (by omega) (by omega)) (by rw [Nat.mul_succ]; omega))
    · exact H _ (by omega) (by omega)
  · exact H _ (by omega) (by omega)

omit [CharZero L] in
theorem delta_bound (f : PowerSeries L) {q : L} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖coeff n (delta q f)‖ ≤ ‖coeff n f‖ := by
  rw [delta,coeff_mk,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hq

theorem matrix_bound (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:L)‖) (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹)
    (h0 : u ≠ 0) (hh : 0 < h) (hd : h < D) (hc : p.Coprime D)
    (i j : Fin 2) (n : ℕ) :
    ‖coeff n (N ((1+u)^h) ((1+u)^(D-h)) ((1+u)^D) i j)‖ ≤
      ((D:ℝ)+1)*(1+n) := by
  let a := (1+u)^h
  let b := (1+u)^(D-h)
  let q := (1+u)^D
  have E : ‖q‖ ≤ 1 := by
    rw [show q = _ from rfl,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((norm_add_le_max _ _).trans
      (max_le (norm_one.le) hu.le))
  have H : ‖coeff n (F a b q)‖ ≤ 1 := by
    rw [F,coeff_mk]
    exact period hp hF hu hs hc h n
  have H' : ‖coeff n (G a b q)‖ ≤ (D:ℝ)*n := by
    rw [G,coeff_mk,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (period hp hF hu hs hc h n)).trans
      (harmonic hp hF hu hs hnorm h0 hh hd n)
  have h₁ : (1:ℝ) ≤ ((D:ℝ)+1)*(1+n) := by nlinarith
  have h₂ : (D:ℝ)*n ≤ ((D:ℝ)+1)*(1+n) := by nlinarith
  fin_cases i <;> fin_cases j
  · exact H.trans h₁
  · exact H'.trans h₂
  · exact (delta_bound _ E n).trans (H.trans h₁)
  · change ‖coeff n (delta q (G a b q) + rescale q (F a b q))‖ ≤ _
    rw [map_add,coeff_rescale]
    apply (norm_add_le_max _ _).trans
    apply max_le ((delta_bound _ E n).trans (H'.trans h₂))
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) E)).trans (H.trans h₁)

theorem restricted (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:L)‖) (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹)
    (h0 : u ≠ 0) (hh : 0 < h) (hd : h < D) (hc : p.Coprime D)
    (i j : Fin 2) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    IsRestricted r (N ((1+u)^h) ((1+u)^(D-h)) ((1+u)^D) i j) := by
  rw [isRestricted_iff']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Analytic.linearMajorant ((D:ℝ)+1) r hr hr').tendsto_atTop_zero
    (fun n => by positivity)
  intro n
  exact mul_le_mul_of_nonneg_right (matrix_bound hp hF hu hs hnorm h0 hh hd hc i j n)
    (pow_nonneg hr _)

theorem one_residue (hp : p.Prime) (hF : ‖(p:L)‖ < 1)
    (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹) {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hN : ‖(n:L)‖ = (n:ℝ)⁻¹) (hD : a ≤ D*n) :
    let j := (a-1)%n + 1
    ‖(j:L)‖ ≤ (if j=n then (D:ℝ) else 1) * ‖(a:L)‖ := by
  intro j
  have hj : 0 < j := Nat.succ_pos _
  have E := Nat.mod_add_div (a-1) n
  have h₀ : a = j + n*((a-1)/n) := by unfold j; omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hb (b : ℕ) (hb : 0 < b) : 1 ≤ ‖(b:L)‖*(b:ℝ) := by
    have H := inverse_integer hp hF hnorm b hb
    have h : 0 < ‖(b:L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hb.ne')
    rw [← one_div,div_le_iff₀ h,mul_comm] at H
    exact H
  split_ifs with he
  · rw [he,hN,inv_le_iff_one_le_mul₀ hn']
    have A : (a:ℝ) ≤ D*(n:ℝ) := by exact_mod_cast hD
    have B := (hb a ha).trans (mul_le_mul_of_nonneg_left A (norm_nonneg _))
    convert B using 1
    ring
  · rw [one_mul]
    have hlt : j < n := lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.mod_lt _ hn)) he
    have H : ‖((n:L)*↑((a-1)/n))‖ < ‖(j:L)‖ := by
      rw [norm_mul,hN]
      refine (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)).trans_lt ?_
      rw [inv_lt_iff_one_lt_mul₀ hn']
      exact (hb j hj).trans_lt (mul_lt_mul_of_pos_left (show (j:ℝ) < n by exact_mod_cast hlt)
        (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hj.ne')))
    conv => rhs; rw [h₀,Nat.cast_add,Nat.cast_mul]
    rw [norm_add_eq_max_of_norm_ne_norm H.ne',max_eq_left H.le]

theorem lower (hp : p.Prime) (hF : ‖(p:L)‖ < 1)
    (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹) (hc : p.Coprime D)
    (hh : 0 < h) (hd : h ≤ D) (k : ℕ) :
    ‖((p^k).factorial:L)‖ ≤ (D:ℝ) * ‖(↑(∏ i ∈ range (p^k), (h+D*i) : ℕ) : L)‖ := by
  let n := p^k
  have hn : 0 < n := pow_pos hp.pos _
  have hN : ‖(n:L)‖ = (n:ℝ)⁻¹ := by simp [n,norm_pow,hnorm]
  let f : Fin n → Fin n := fun i => ⟨(h-1+D*i.val)%n,Nat.mod_lt _ hn⟩
  have hi : Function.Injective f := by
    intro i j he
    have H : h-1+D*i.val ≡ h-1+D*j.val [MOD n] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (hc.pow_left k)
      (H.add_left_cancel' _)).eq_of_lt_of_lt i.isLt j.isLt)
  let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have he (i : Fin n) : (e i).val = (h+D*i.val-1)%n := by
    change (h-1+D*i.val)%n = _
    congr 1
    omega
  have H (i : Fin n) :
      ‖(↑((e i).val+1):L)‖ ≤ (if (e i).val+1=n then (D:ℝ) else 1) *
        ‖(↑(h+D*i.val:ℕ):L)‖ := by
    rw [he]
    apply one_residue hp hF hnorm (by omega) hn hN
    have H := Nat.mul_le_mul_left D i.isLt
    rw [Nat.mul_succ] at H
    omega
  have T := prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg _) (fun i _ => H i)
  rw [prod_mul_distrib,Equiv.prod_comp e (fun j => ‖(↑(j.val+1):L)‖),
    Equiv.prod_comp e (fun j => if j.val+1=n then (D:ℝ) else 1)] at T
  have V : (∏ j : Fin n, if j.val+1=n then (D:ℝ) else 1) = D := by
    rw [prod_eq_single (⟨n-1,by omega⟩:Fin n)]
    · simp [Nat.sub_add_cancel hn]
    · intro i _ h
      rw [ite_eq_right_iff]
      intro hh
      exact False.elim (h (Fin.ext (by simp; omega)))
    · simp
  rw [V] at T
  rw [← prod_range_add_one_eq_factorial,Nat.cast_prod,Nat.cast_prod,norm_prod,norm_prod,
    ← Fin.prod_univ_eq_prod_range,← Fin.prod_univ_eq_prod_range]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using T

def center (L : Type*) [Field L] (D h n : ℕ) : L :=
  (↑(∏ i ∈ range n, (h+D*i) : ℕ) : L) / ((D:L)^n*(n.factorial:L))

omit [CharZero L] in
theorem center_norm (hp : p.Prime) (hc : p.Coprime D) (hF : ‖(p:L)‖ < 1)
    (h n : ℕ) :
    ‖center L D h n‖ = ‖(↑(∏ i ∈ range n, (h+D*i) : ℕ) : L)‖ / ‖(n.factorial:L)‖ := by
  rw [center,norm_div,norm_mul,norm_pow,unitCast hp hF (hp.coprime_iff_not_dvd.mp hc),
    one_pow,one_mul]

theorem center_lower (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹)
    (hc : p.Coprime D) (hh : 0 < h) (hd : h ≤ D) (k : ℕ) :
    (D:ℝ)⁻¹ ≤ ‖center L D h (p^k)‖ := by
  have H := hh.trans_le hd
  rw [center_norm hp hc hF,inv_le_iff_one_le_mul₀ (by positivity : 0 < (D:ℝ)),
    mul_comm,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero _))),one_mul]
  exact lower hp hF hnorm hc hh hd k

def classicalF (L : Type*) [Field L] (D h : ℕ) :=
  mk (fun n => center L D h n * center L D (D-h) n)

theorem sharp (hp : p.Prime) (hF : ‖(p:L)‖ < 1) (hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹)
    (hc : p.Coprime D) (hh : 0 < h) (hd : h < D) {r : ℝ} (hr : 0 ≤ r) :
    IsRestricted r (classicalF L D h) ↔ r < 1 := by
  rw [isRestricted_iff']
  simp only [classicalF,coeff_mk,norm_mul]
  constructor
  · intro H
    by_contra! hR
    have hD := hh.trans hd
    have he := H.comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
    obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (by positivity :
      0 < (D:ℝ)⁻¹*(D:ℝ)⁻¹))).exists
    exact (not_lt_of_ge ((mul_le_mul (center_lower hp hF hnorm hc hh hd.le k)
      (center_lower hp hF hnorm hc (by omega : 0 < D-h) (by omega) k)
      (by positivity) (norm_nonneg _)).trans (le_mul_of_one_le_right
        (by positivity) (one_le_pow₀ hR)))) hk
  · intro hR
    have H (b n : ℕ) : ‖center L D b n‖ ≤ 1 := by
      rw [center_norm hp hc hF]
      exact div_le_one_of_le₀ (progression hF hc hp.pos b n) (norm_nonneg _)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hR) (fun n => by positivity)
    intro n
    exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (H _ _)).trans (H _ _))

end PaperProofs.RestrictedPeriod
