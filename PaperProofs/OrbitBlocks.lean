import PaperProofs.AnalyticLimits
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Complete arithmetic progressions in the cyclotomic limit. The choice
h = D is intentional: it supplies the denominator progression. -/
noncomputable section
open Filter Topology Finset
namespace PaperProofs.Orbit

variable {m D h t : ℕ} {ξ : ℂ}

structure Block (m D h t : ℕ) : Prop where
  hm : 0 < m
  cop : m.Coprime D
  hh : 0 < h
  hd : h ≤ D
  ht : 0 < t
  td : t ≤ D
  residue : m*t ≡ h [MOD D]

def expo (m D h i j : ℕ) := D*(i*m+j)+h

theorem Block.index (b : Block m D h t) (i : ℕ) :
    ∃ j < m, expo m D h i j = m*(D*i+t) := by
  have hd := b.hh.trans_le b.hd
  have hp := Nat.mul_pos b.hm b.ht
  have hl : h ≤ m*t := by
    by_contra! hlt
    have := (Nat.modEq_iff_dvd' hlt.le).mp b.residue
    have := Nat.le_of_dvd (by omega : 0 < h-m*t) this
    have := b.hd
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hl).mp b.residue.symm
  have he : D*j+h = m*t := by omega
  refine ⟨j,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := D)
    have hu := Nat.mul_le_mul_left m b.td
    rw [mul_comm m D] at hu
    have := b.hh
    omega
  · unfold expo
    rw [mul_add, add_assoc, he, mul_add m]
    ring

theorem Block.permute (b : Block m D h t) (i : ℕ)
    (F : ℕ → ℂ) :
    (∏ j ∈ range m, F (expo m D h i j % m)) = ∏ j ∈ range m, F j := by
  let f := fun j (_ : j ∈ range m) => expo m D h i j % m
  have hf (j) (hj : j ∈ range m) : f j hj ∈ range m := mem_range.mpr (Nat.mod_lt _ b.hm)
  have hi (j k) (hj : j ∈ range m) (hk : k ∈ range m) (e : f j hj = f k hk) :
      j = k := by
    have r : expo m D h i j ≡ expo m D h i k [MOD m] := e
    exact (Nat.ModEq.add_left_cancel' (i*m) (Nat.ModEq.cancel_left_of_coprime b.cop
      (Nat.ModEq.add_right_cancel' h r))).eq_of_lt_of_lt (mem_range.mp hj) (mem_range.mp hk)
  refine prod_bij f hf (fun j hj k hk => hi j k hj hk) ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨j,hj,e⟩ := surj_on_of_inj_on_of_card_le f hf hi le_rfl k hk
  exact ⟨j,hj,e.symm⟩

theorem Block.single (b : Block m D h t) (i : ℕ) :
    ∃ j ∈ range m, expo m D h i j = m*(D*i+t) ∧
      ∀ k ∈ range m, k ≠ j → ¬m ∣ expo m D h i k := by
  obtain ⟨j,hj,e⟩ := b.index i
  refine ⟨j,mem_range.mpr hj,e,?_⟩
  intro k hk hkj hd
  have r : expo m D h i k ≡ expo m D h i j [MOD m] := by
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  exact hkj ((Nat.ModEq.add_left_cancel' (i*m) (Nat.ModEq.cancel_left_of_coprime b.cop
    (Nat.ModEq.add_right_cancel' h r))).eq_of_lt_of_lt (mem_range.mp hk) hj)

def phase (ξ : ℂ) (j : ℕ) := if j = 0 then (1:ℂ) else 1 - ξ^j

def leading (m : ℕ) (ξ : ℂ) (n : ℕ) : ℂ := if m ∣ n then (n:ℂ) else 1 - ξ^n

theorem Block.product (b : Block m D h t) (hz : IsPrimitiveRoot ξ m) (i : ℕ) :
    (∏ j ∈ range m, leading m ξ (expo m D h i j)) =
      (m*(D*i+t) : ℕ) * ∏ j ∈ range m, phase ξ j := by
  have step (n : ℕ) : leading m ξ n =
      (if m ∣ n then (n:ℂ) else 1) * phase ξ (n%m) := by
    unfold leading phase
    rw [pow_eq_pow_of_modEq (Nat.mod_modEq n m) hz.pow_eq_one]
    by_cases h0 : n%m=0 <;> simp [Nat.dvd_iff_mod_eq_zero,h0]
  simp_rw [step]
  rw [prod_mul_distrib,b.permute]
  obtain ⟨j,hj,e,hk⟩ := b.single i
  rw [prod_eq_single_of_mem j hj (fun k h l => ite_eq_right (hk k h l)),e,ite_eq_left (dvd_mul_right _ _)]

theorem Block.harmonic (b : Block m D h t) (i : ℕ) :
    (∑ j ∈ range m, if m ∣ expo m D h i j then
      ((D*m : ℕ):ℂ) / (expo m D h i j : ℂ) else 0) =
      ((D*m : ℕ):ℂ) / ((m*(D*i+t) : ℕ):ℂ) := by
  obtain ⟨j,hj,e,hk⟩ := b.single i
  rw [sum_eq_single_of_mem j hj (fun k h l => ite_eq_right (hk k h l)),e,ite_eq_left (dvd_mul_right _ _)]

def raw (ξ : ℂ) (n : ℕ) (r : ℝ) : ℂ := 1 - ((r:ℂ)*ξ)^n

def logTerm (D m : ℕ) (ξ : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  (1-(r:ℂ)^(D*m))*((r:ℂ)*ξ)^n / raw ξ n r

theorem rawLimit (ξ : ℂ) (n : ℕ) :
    Tendsto (raw ξ n) (𝓝[<] 1) (𝓝 (1 - ξ^n)) := by
  have hc : Continuous (raw ξ n) := by unfold raw; fun_prop
  simpa [raw] using hc.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto

theorem leadingLimit (hz : IsPrimitiveRoot ξ m) (n : ℕ) :
    Tendsto (fun r : ℝ => raw ξ n r / (if m ∣ n then 1-(r:ℂ) else 1))
      (𝓝[<] 1) (𝓝 (leading m ξ n)) := by
  by_cases hn : m ∣ n
  · have hc := (Complex.continuous_ofReal.tendsto _).comp
      (Analytic.zeroPhase n 1 one_ne_zero)
    simpa [raw,mul_pow,(hz.pow_eq_one_iff_dvd n).mpr hn,leading,hn,Function.comp_def] using hc
  · simpa [leading,hn] using rawLimit ξ n

theorem logLimit (hz : IsPrimitiveRoot ξ m) (D n : ℕ) (hn : 0 < n) :
    Tendsto (logTerm D m ξ n) (𝓝[<] 1)
      (𝓝 (if m ∣ n then ((D*m : ℕ):ℂ) / n else 0)) := by
  unfold logTerm
  by_cases hd : m ∣ n
  · have hc := (Complex.continuous_ofReal.tendsto _).comp
      (Analytic.logPhase (D*m) n hn.ne')
    simpa [raw,logTerm,mul_pow,(hz.pow_eq_one_iff_dvd n).mpr hd,hd,Function.comp_def] using hc
  · have hc : Continuous (fun r : ℝ => (1-(r:ℂ)^(D*m))*((r:ℂ)*ξ)^n) := by fun_prop
    have hu := sub_ne_zero.mpr (Ne.symm (mt (hz.pow_eq_one_iff_dvd n).mp hd))
    rw [ite_eq_right hd]
    have H := (hc.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto.div
      (rawLimit ξ n) hu
    simp only [Complex.ofReal_one,one_pow,sub_self,zero_mul,zero_div] at H
    exact H

theorem Block.productLimit (b : Block m D h t) (hz : IsPrimitiveRoot ξ m) (i : ℕ) :
    Tendsto (fun r : ℝ => (∏ j ∈ range m, raw ξ (expo m D h i j) r) / (1-(r:ℂ)))
      (𝓝[<] 1) (𝓝 ((m*(D*i+t) : ℕ) * ∏ j ∈ range m, phase ξ j)) := by
  rw [← b.product hz i]
  have H := tendsto_finsetProd (range m) (fun j _ => leadingLimit hz (expo m D h i j))
  refine H.congr (fun r => ?_)
  rw [prod_div_distrib]
  obtain ⟨j,hj,e,hk⟩ := b.single i
  congr 1
  rw [prod_eq_single_of_mem j hj (fun k h l => ite_eq_right (hk k h l)),e,ite_eq_left (dvd_mul_right _ _)]

theorem Block.sumLimit (b : Block m D h t) (hz : IsPrimitiveRoot ξ m) (i : ℕ) :
    Tendsto (fun r : ℝ => ∑ j ∈ range m, logTerm D m ξ (expo m D h i j) r)
      (𝓝[<] 1) (𝓝 (((D*m : ℕ):ℂ) / ((m*(D*i+t) : ℕ):ℂ))) := by
  rw [← b.harmonic i]
  exact tendsto_finsetSum (range m) (fun j _ => logLimit hz D (expo m D h i j)
    (Nat.add_pos_right _ b.hh))

theorem Block.den (b : Block m D h t) : Block m D D D :=
  ⟨b.hm,b.cop,b.hh.trans_le b.hd,le_rfl,b.hh.trans_le b.hd,le_rfl,by simp [Nat.ModEq]⟩

theorem Block.complement (b : Block m D h t) (hd : h < D) (ht : t < D) :
    Block m D (D-h) (D-t) := by
  refine ⟨b.hm,b.cop,by omega,Nat.sub_le _ _,by omega,Nat.sub_le _ _,?_⟩
  apply Nat.ModEq.add_right_cancel b.residue
  rw [← mul_add,Nat.sub_add_cancel ht.le,Nat.sub_add_cancel hd.le]
  simp [Nat.ModEq]

def ratio (D h n : ℕ) (ξ : ℂ) (r : ℝ) :=
  ∏ j ∈ range n, raw ξ (D*j+h) r / raw ξ (D*j+D) r

def harm (D m h n : ℕ) (ξ : ℂ) (r : ℝ) :=
  ∑ j ∈ range n, logTerm D m ξ (D*j+h) r

def cprod (D t k : ℕ) : ℂ :=
  ∏ i ∈ range k, ((D*i+t : ℕ):ℂ) / ((D*i+D : ℕ):ℂ)

def csum (D t k : ℕ) : ℂ :=
  ∑ i ∈ range k, (D:ℂ) / ((D*i+t : ℕ):ℂ)

theorem phase_ne (_hm : 0 < m) (hz : IsPrimitiveRoot ξ m) :
    ∏ j ∈ range m, phase ξ j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  by_cases h : i = 0
  · simp [phase,h]
  rw [phase,ite_eq_right h]
  exact sub_ne_zero.mpr (fun he =>
    (not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
      ((hz.pow_eq_one_iff_dvd i).mp he.symm))) (mem_range.mp hi))

theorem Block.ratioLimit (b : Block m D h t) (hz : IsPrimitiveRoot ξ m) (k : ℕ) :
    Tendsto (ratio D h (k*m) ξ) (𝓝[<] 1) (𝓝 (cprod D t k)) := by
  induction k with
  | zero => unfold ratio; simp [cprod]
  | succ k ih =>
    have hm : (m:ℂ) ≠ 0 := by exact_mod_cast b.hm.ne'
    have hD := b.hh.trans_le b.hd
    have hu : ((m*(D*k+D) : ℕ):ℂ) * ∏ j ∈ range m, phase ξ j ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Nat.mul_pos b.hm (Nat.add_pos_right _ hD)).ne')
        (phase_ne b.hm hz)
    have H := (b.productLimit hz k).div (b.den.productLimit hz k) hu
    rw [mul_div_mul_right _ _ (phase_ne b.hm hz), Nat.cast_mul, Nat.cast_mul (α := ℂ) m,
      mul_div_mul_left _ _ hm] at H
    rw [cprod,prod_range_succ]
    refine (ih.mul H).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : (1:ℂ)-(r:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast
      (ne_of_gt (show r < 1 from hr)))
    simp only [Pi.div_apply,ratio,Nat.succ_mul,prod_range_add,
      div_div_div_cancel_right₀ hn,expo,prod_div_distrib,div_mul_div_comm]

theorem Block.harmLimit (b : Block m D h t) (hz : IsPrimitiveRoot ξ m) (k : ℕ) :
    Tendsto (harm D m h (k*m) ξ) (𝓝[<] 1) (𝓝 (csum D t k)) := by
  induction k with
  | zero => unfold harm; simp [csum]
  | succ k ih =>
    have hm : (m:ℂ) ≠ 0 := by exact_mod_cast b.hm.ne'
    have H := b.sumLimit hz k
    rw [Nat.cast_mul, Nat.cast_mul (α := ℂ) m, mul_comm (D:ℂ),
      mul_div_mul_left _ _ hm] at H
    rw [csum,sum_range_succ]
    refine (ih.add H).congr (fun r => ?_)
    simp only [harm,Nat.succ_mul,sum_range_add,expo]

theorem Block.tail (b : Block m D h t) (hz : IsPrimitiveRoot ξ m)
    (k l : ℕ) (hl : l < m) :
    Tendsto (ratio D h (k*m+l) ξ) (𝓝[<] 1) (𝓝 (cprod D t k * ratio D h l ξ 1)) := by
  have shift (a j : ℕ) : ξ^(D*(k*m+j)+a) = ξ^(D*j+a) := by
    rw [mul_add,add_assoc,pow_add,← mul_assoc,pow_mul' ξ (D*k),hz.pow_eq_one,one_pow,one_mul]
  have H (j) (hj : j ∈ range l) :
      Tendsto (fun r => raw ξ (D*(k*m+j)+h) r / raw ξ (D*(k*m+j)+D) r)
        (𝓝[<] 1) (𝓝 (raw ξ (D*j+h) 1 / raw ξ (D*j+D) 1)) := by
    have hu : 1 - ξ^(D*(k*m+j)+D) ≠ 0 := by
      rw [shift,← mul_add_one]
      apply sub_ne_zero.mpr
      intro he
      have hd := b.cop.dvd_of_dvd_mul_left ((hz.pow_eq_one_iff_dvd _).mp he.symm)
      exact (not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos _) hd))
        (lt_of_le_of_lt (mem_range.mp hj) hl)
    have H := (rawLimit ξ (D*(k*m+j)+h)).div (rawLimit ξ (D*(k*m+j)+D)) hu
    rw [shift,shift] at H
    simp only [raw,Complex.ofReal_one,one_mul]
    exact H
  refine ((b.ratioLimit hz k).mul (tendsto_finsetProd (range l) H)).congr (fun r => ?_)
  simp only [ratio,prod_range_add]

theorem Block.allSum (b : Block m D h t) (hz : IsPrimitiveRoot ξ m) (k l : ℕ) :
    ∃ e : ℂ, Tendsto (harm D m h (k*m+l) ξ) (𝓝[<] 1) (𝓝 (csum D t k + e)) ∧
      ratio D h l ξ 1 * e = 0 := by
  let f (j : ℕ) := if m ∣ D*(k*m+j)+h then
    ((D*m : ℕ):ℂ) / ((D*(k*m+j)+h : ℕ):ℂ) else 0
  refine ⟨∑ j ∈ range l, f j,?_,?_⟩
  · have H := tendsto_finsetSum (range l) (fun j _ =>
      logLimit hz D (D*(k*m+j)+h) (Nat.add_pos_right _ b.hh))
    refine ((b.harmLimit hz k).add H).congr (fun r => ?_)
    simp only [harm,sum_range_add]
  · rw [mul_sum]
    apply sum_eq_zero
    intro j hj
    unfold f
    split
    · rename_i he
      rw [mul_add,add_assoc,← mul_assoc] at he
      have hd := (Nat.dvd_add_right (dvd_mul_left m (D*k))).mp he
      apply mul_eq_zero_of_left
      unfold ratio
      apply prod_eq_zero hj
      simp [raw,(hz.pow_eq_one_iff_dvd _).mpr hd]
    · exact mul_zero _

def coeff (D h n : ℕ) (ξ : ℂ) (r : ℝ) :=
  ratio D h n ξ r * ratio D (D-h) n ξ r

def logCoeff (D m h n : ℕ) (ξ : ℂ) (r : ℝ) :=
  coeff D h n ξ r * (harm D m h n ξ r + harm D m (D-h) n ξ r -
    (harm D m D n ξ r + harm D m D n ξ r))

def classical (D t k : ℕ) := cprod D t k * cprod D (D-t) k
def companion (D t k : ℕ) := classical D t k *
  (csum D t k + csum D (D-t) k - (csum D D k + csum D D k))

theorem Block.coefficients (b : Block m D h t) (hd : h < D) (ht : t < D)
    (hz : IsPrimitiveRoot ξ m) (k l : ℕ) (hl : l < m) :
    Tendsto (coeff D h (k*m+l) ξ) (𝓝[<] 1) (𝓝 (classical D t k * coeff D h l ξ 1)) ∧
    Tendsto (logCoeff D m h (k*m+l) ξ) (𝓝[<] 1) (𝓝 (companion D t k * coeff D h l ξ 1)) := by
  have b' := b.complement hd ht
  have H := (b.tail hz k l hl).mul (b'.tail hz k l hl)
  rw [mul_mul_mul_comm] at H
  refine ⟨H,?_⟩
  obtain ⟨e,he,h0⟩ := b.allSum hz k l
  obtain ⟨f,hf,h1⟩ := b'.allSum hz k l
  obtain ⟨g,hg,h2⟩ := b.den.allSum hz k l
  have hc : ratio D D l ξ 1 = 1 := by
    apply prod_eq_one
    intro j hj
    apply div_self
    simp only [raw,Complex.ofReal_one,one_mul,← mul_add_one]
    apply sub_ne_zero.mpr
    intro hu
    have hu' := b.cop.dvd_of_dvd_mul_left ((hz.pow_eq_one_iff_dvd _).mp hu.symm)
    exact (not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos _) hu')) (lt_of_le_of_lt (mem_range.mp hj) hl)
  rw [hc,one_mul] at h2
  rw [h2,add_zero] at hg
  have L := H.mul ((he.add hf).sub (hg.add hg))
  have heq : coeff D h l ξ 1 * e = 0 := by
    rw [coeff,mul_comm (ratio D h l ξ 1), mul_assoc,h0,mul_zero]
  have hfq : coeff D h l ξ 1 * f = 0 := by rw [coeff,mul_assoc,h1,mul_zero]
  have htgt : companion D t k * coeff D h l ξ 1 =
      (cprod D t k * cprod D (D-t) k * (ratio D h l ξ 1 * ratio D (D-h) l ξ 1)) *
        (csum D t k + e + (csum D (D-t) k + f) - (csum D D k + csum D D k)) := by
    unfold companion classical
    unfold coeff at *
    linear_combination -(cprod D t k * cprod D (D-t) k) * heq -
      (cprod D t k * cprod D (D-t) k) * hfq
  rw [htgt]
  exact L

/-- A nonzero phase stays uniformly away from the pole on the whole ray.
The triangle inequality gives |1-z| ≤ 2 |1-a z|. -/
theorem phaseBound (hm : 0 < m) (hz : IsPrimitiveRoot ξ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ¬m ∣ n → ∀ a : ℝ, 0 ≤ a →
      ‖(1-(a:ℂ)*ξ^n)⁻¹‖ ≤ C := by
  let f (i : ℕ) := 2 * ‖(1-ξ^i)⁻¹‖
  have hf (i : ℕ) (_ : i ∈ range m) : 0 ≤ f i := by unfold f; positivity
  refine ⟨1 + ∑ i ∈ range m, f i, le_add_of_nonneg_right (sum_nonneg hf),?_⟩
  intro n hn a ha
  have h := single_le_sum hf (mem_range.mpr (Nat.mod_lt n hm))
  unfold f at h
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq n m) hz.pow_eq_one] at h
  refine le_trans ?_ (h.trans (le_add_of_nonneg_left zero_le_one))
  have hu : ‖ξ^n‖ = 1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne',one_pow]
  have ha' : |1-a| ≤ ‖1-(a:ℂ)*ξ^n‖ := by
    simpa [hu,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using
      abs_norm_sub_norm_le (1:ℂ) ((a:ℂ)*ξ^n)
  have he := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) ((a:ℂ)*ξ^n) (ξ^n)
  rw [← sub_one_mul,norm_mul,hu,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm a] at he
  simp only [Complex.ofReal_one] at he
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (mt (hz.pow_eq_one_iff_dvd n).mp hn)))
  have hp' : 0 < ‖1-(a:ℂ)*ξ^n‖ := by linarith
  rw [norm_inv,norm_inv,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hp' hp]
  linarith

theorem Block.matching (b : Block m D h t) (i : ℕ) :
    ∃ e : Equiv.Perm (Fin m), ∀ j : Fin m,
      expo m D h i j ≡ expo m D D i (e j) [MOD m] := by
  let f (a : ℕ) (j : Fin m) : Fin m := ⟨expo m D a i j % m,Nat.mod_lt _ b.hm⟩
  have hi (a : ℕ) : Function.Injective (f a) := by
    intro j k he
    have H : expo m D a i j ≡ expo m D a i k [MOD m] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.add_left_cancel' (i*m) (Nat.ModEq.cancel_left_of_coprime b.cop
      (Nat.ModEq.add_right_cancel' a H))).eq_of_lt_of_lt j.isLt k.isLt)
  let e (a) := Equiv.ofBijective (f a) ⟨hi a,Finite.surjective_of_injective (hi a)⟩
  exact ⟨(e h).trans (e D).symm,fun j =>
    congrArg Fin.val ((e D).apply_symm_apply (e h j)).symm⟩

theorem Block.bounds (b : Block m D h t) (i : ℕ) (j : Fin m) :
    D*(i*m) ≤ expo m D h i j ∧ expo m D h i j ≤ D*((i+1)*m) := by
  have H := Nat.mul_le_mul_left D (show i*m+j.val+1 ≤ (i+1)*m by
    rw [Nat.succ_mul]; have := j.isLt; omega)
  rw [Nat.mul_succ] at H
  have := b.hd
  unfold expo
  exact ⟨(Nat.mul_le_mul_left D (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),by omega⟩

theorem Block.zeroOrder (b : Block m D h t) (i : ℕ) (j : Fin m)
    (hj : m ∣ expo m D D i j) : expo m D D i j = D*((i+1)*m) := by
  unfold expo at *
  rw [← Nat.mul_succ] at *
  have he := b.cop.dvd_of_dvd_mul_left hj
  rw [Nat.succ_eq_add_one,add_assoc] at he
  have hd := (Nat.dvd_add_right (dvd_mul_left _ _)).mp he
  have hl := Nat.le_of_dvd (Nat.succ_pos _) hd
  have := j.isLt
  rw [Nat.succ_mul]
  congr 1
  omega

variable {C r : ℝ}

def width (D m i : ℕ) (r : ℝ) := r^(D*(i*m)) - r^(D*((i+1)*m))

theorem Block.blockBound (b : Block m D h t) (hz : IsPrimitiveRoot ξ m)
    (hr : 0 ≤ r) (hr' : r < 1) (hc : 1 ≤ C)
    (hu : ∀ n : ℕ, ¬m ∣ n → ∀ a : ℝ, 0 ≤ a → ‖(1-(a:ℂ)*ξ^n)⁻¹‖ ≤ C) (i : ℕ) :
    ‖∏ j ∈ range m, raw ξ (expo m D h i j) r / raw ξ (expo m D D i j) r‖ ≤
      Real.exp (m * (C * width D m i r)) := by
  obtain ⟨e,he⟩ := b.matching i
  rw [← Fin.prod_univ_eq_prod_range,prod_div_distrib,
    ← Equiv.prod_comp e (fun j => raw ξ (expo m D D i j) r),← prod_div_distrib,
    norm_prod,Real.exp_nat_mul]
  have constant (x : ℝ) : x^m = ∏ _j : Fin m, x := by simp
  rw [constant]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  let a := expo m D h i j
  let d := expo m D D i (e j)
  have heq : ξ^a = ξ^d := pow_eq_pow_of_modEq (he j) hz.pow_eq_one
  have H (s : ℕ) (hs : D*(i*m) ≤ s ∧ s ≤ D*((i+1)*m)) :
      r^(D*((i+1)*m)) ≤ r^s ∧ r^s ≤ r^(D*(i*m)) :=
    ⟨pow_le_pow_of_le_one hr hr'.le hs.2,pow_le_pow_of_le_one hr hr'.le hs.1⟩
  have ha := H a (b.bounds i j)
  have hd := H d (b.den.bounds i (e j))
  have hp : |r^a-r^d| ≤ width D m i r := by unfold width; rw [abs_le]; constructor <;> linarith
  change ‖raw ξ a r / raw ξ d r‖ ≤ _
  simp only [raw,mul_pow,heq,← Complex.ofReal_pow]
  by_cases hm : m ∣ d
  · have hh : d = D*((i+1)*m) := b.zeroOrder i (e j) hm
    have le : r^d ≤ r^a := hh ▸ ha.1
    have hn : 0 ≤ width D m i r := (abs_nonneg _).trans hp
    have hC : 0 ≤ C := zero_le_one.trans hc
    refine le_trans ?_ (Real.one_le_exp (mul_nonneg hC hn))
    rw [(hz.pow_eq_one_iff_dvd _).mpr hm,mul_one,mul_one,norm_div,
      ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr'.le)),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr'.le))]
    exact div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr (pow_le_one₀ hr hr'.le))
  · have hn : ‖ξ^d‖ = 1 := by
      rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one b.hm.ne',one_pow]
    exact (Analytic.phaseEstimate _ _ _ _ _ hn hp (hu d hm _ (pow_nonneg hr _))).trans
      (by rw [add_comm]; exact Real.add_one_le_exp _)

def bound (m : ℕ) (C : ℝ) := Real.exp (m*C) * (2*C)^m

theorem Block.boundRatio (b : Block m D h t) (hz : IsPrimitiveRoot ξ m)
    (hr : 0 ≤ r) (hr' : r < 1) (hc : 1 ≤ C)
    (hu : ∀ n : ℕ, ¬m ∣ n → ∀ a : ℝ, 0 ≤ a → ‖(1-(a:ℂ)*ξ^n)⁻¹‖ ≤ C) (n : ℕ) :
    ‖ratio D h n ξ r‖ ≤ bound m C := by
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have H (k : ℕ) : ‖ratio D h (k*m) ξ r‖ ≤
      Real.exp (m*C*(1-r^(D*(k*m)))) := by
    induction k with
    | zero => simp [ratio]
    | succ k ih =>
      have h := mul_le_mul ih (b.blockBound hz hr hr' hc hu k) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [← Real.exp_add,width] at h
      rw [ratio,Nat.succ_mul,prod_range_add,norm_mul]
      convert h using 2 <;> first | rfl | (rw [Nat.succ_mul]; ring)
  let k := n/m
  let l := n%m
  have hl : l < m := Nat.mod_lt _ b.hm
  have h1 : ‖ratio D h (k*m) ξ r‖ ≤ Real.exp (m*C) :=
    (H k).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (pow_nonneg hr _))))
  have h2 : ‖∏ j ∈ range l, raw ξ (D*(k*m+j)+h) r / raw ξ (D*(k*m+j)+D) r‖ ≤
      (2*C)^m := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 2*C) hl.le)
    rw [norm_prod,show (2*C)^l = ∏ _j ∈ range l, 2*C by simp]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j hj
    have hu' : ¬ m ∣ D*(k*m+j)+D := by
      intro hd
      have he := b.zeroOrder k ⟨j,(mem_range.mp hj).trans hl⟩ hd
      unfold expo at he
      rw [← Nat.mul_succ,Nat.succ_mul] at he
      have := Nat.eq_of_mul_eq_mul_left (b.hh.trans_le b.hd) he
      simp only at this
      have := mem_range.mp hj
      omega
    rw [div_eq_mul_inv,norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
    · apply (norm_sub_le _ _).trans
      rw [norm_one,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
        Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one b.hm.ne',mul_one]
      linarith [pow_le_one₀ hr hr'.le (n := D*(k*m+j)+h)]
    · rw [raw,mul_pow,← Complex.ofReal_pow]
      exact hu _ hu' _ (pow_nonneg hr _)
  have he : n = k*m+l := by rw [mul_comm k]; exact (Nat.div_add_mod n m).symm
  rw [he,ratio,prod_range_add,norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le

theorem logBound (hm : 0 < m) (hz : IsPrimitiveRoot ξ m) (D n : ℕ)
    (hr : 0 ≤ r) (hr' : r < 1) (hn : 0 < n) :
    ‖logTerm D m ξ n r‖ ≤ ((D*m : ℕ):ℝ) := by
  have h : ‖((r:ℂ)*ξ)^n‖ ≤ r := by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne',mul_one]
    exact pow_le_of_le_one hr hr'.le hn.ne'
  have hu : 1-r ≤ ‖raw ξ n r‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one]
    exact sub_le_sub_left h _
  have hx := one_add_mul_le_pow (by linarith : -2 ≤ r-1) (D*m)
  rw [add_sub_cancel] at hx
  rw [logTerm,norm_div,norm_mul,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr'.le))]
  apply (div_le_iff₀ (lt_of_lt_of_le (sub_pos.mpr hr') hu)).mpr
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ hr hr'.le))
    (h.trans hr'.le)).trans ((show 1-r^(D*m) ≤ ((D*m:ℕ):ℝ)*(1-r) by linarith).trans
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))

theorem Block.majorants (b : Block m D h t) (hd : h < D) (ht : t < D)
    (hz : IsPrimitiveRoot ξ m) :
    ∃ B : ℝ, ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n : ℕ,
      ‖coeff D h n ξ r‖ ≤ B*(1+n:ℝ) ∧ ‖logCoeff D m h n ξ r‖ ≤ B*(1+n:ℝ) := by
  obtain ⟨C,hc,hu⟩ := phaseBound b.hm hz
  let M := (bound m C)^2
  have hp : 0 ≤ M := sq_nonneg _
  let a := ((D*m : ℕ):ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  refine ⟨M*(1+4*a),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Set.Ioi (0:ℝ) ∈ 𝓝 1) |> mem_nhdsWithin_of_mem_nhds]
    with r hr' hr n
  have hr0 := (show 0 < r from hr).le
  have h1 := b.boundRatio hz hr0 hr' hc hu n
  have h2 := (b.complement hd ht).boundRatio hz hr0 hr' hc hu n
  have h3 : ‖coeff D h n ξ r‖ ≤ M := by
    rw [coeff,norm_mul]
    exact (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq (sq _).symm
  have HH (l : ℕ) (hl : 0 < l) : ‖harm D m l n ξ r‖ ≤ n*a := by
    apply (norm_sum_le _ _).trans
    simpa [a] using sum_le_sum (s := range n)
      (fun j _ => logBound b.hm hz D (D*j+l) hr0 hr' (Nat.add_pos_right _ hl))
  constructor
  · refine h3.trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right hp (one_le_mul_of_one_le_of_one_le (by linarith) (by simp))
  · rw [logCoeff,norm_mul,mul_assoc M]
    apply mul_le_mul h3 _ (norm_nonneg _) hp
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    have H := HH h b.hh
    have H' := HH (D-h) (Nat.sub_pos_of_lt hd)
    have H'' := HH D (b.hh.trans_le b.hd)
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem regroup (hm : 0 < m) (v w : ℕ → ℂ) (x : ℂ)
    (hs : Summable (fun n : ℕ => v (n/m) * w (n%m) * x^n)) :
    ∑' n : ℕ, v (n/m) * w (n%m) * x^n =
      (∑ l ∈ range m, w l * x^l) * ∑' k : ℕ, v k * (x^m)^k := by
  let : NeZero m := ⟨hm.ne'⟩
  let f := fun n : ℕ => v (n/m) * w (n%m) * x^n
  let e := (Nat.divModEquiv m).symm
  have H := e.summable_iff.mpr (show Summable f from hs)
  change ∑' n, f n = _
  rw [← e.tsum_eq f]
  change ∑' p, (f ∘ e) p = _
  rw [H.tsum_prod,mul_comm,← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [tsum_fintype,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have E := (Nat.divModEquiv m).apply_symm_apply (k,j)
  have hq : e (k,j) / m = k := congrArg Prod.fst E
  have hl : e (k,j) % m = j.val := congrArg (fun p => p.2.val) E
  simp only [Function.comp_apply,f,hq,hl]
  simp only [e,Nat.divModEquiv_symm_apply,pow_add,← pow_mul]
  rw [mul_comm k m]
  ring

theorem uniformFactor {ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (a : ℕ → ℝ → ℂ) (v w : ℕ → ℂ) (B : ℝ)
    (hl : ∀ k l : ℕ, l < m → Tendsto (a (k*m+l)) (𝓝[<] 1) (𝓝 (v k * w l)))
    (hb : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n, ‖a n r‖ ≤ B*(1+n:ℝ)) :
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n, a n r * x^n)
      (fun x => (∑ l ∈ range m, w l * x^l) * ∑' k, v k * (x^m)^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} := by
  have h (n : ℕ) : Tendsto (a n) (𝓝[<] 1) (𝓝 (v (n/m)*w (n%m))) := by
    have H := hl (n/m) (n%m) (Nat.mod_lt n hm)
    rw [mul_comm (n/m),Nat.div_add_mod] at H
    exact H
  refine (Analytic.uniformDisk (fun r n => a n r) (fun n => v (n/m)*w (n%m))
    B ρ hρ hr h hb).congr_right ?_
  intro x hx
  exact regroup hm v w x (Analytic.diskSummable hρ hr (show ‖x‖ ≤ ρ from hx)
    (fun n => le_of_tendsto (h n).norm (hb.mono fun _ hi => hi n)))

def poly (D m h : ℕ) (ξ x : ℂ) := ∑ l ∈ range m, coeff D h l ξ 1 * x^l

/-- The locally uniform two-column limit, with no assumed coefficient bounds,
convergence hypotheses, or restriction to the four elliptic denominators. -/
theorem Block.radial (b : Block m D h t) (hd : h < D) (ht : t < D)
    (hz : IsPrimitiveRoot ξ m) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n, coeff D h n ξ r * x^n)
      (fun x => poly D m h ξ x * ∑' k, classical D t k * (x^m)^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} ∧
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n, logCoeff D m h n ξ r * x^n)
      (fun x => poly D m h ξ x * ∑' k, companion D t k * (x^m)^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} := by
  obtain ⟨B,hB⟩ := b.majorants hd ht hz
  exact ⟨uniformFactor b.hm hρ hr (fun n => coeff D h n ξ) (classical D t)
    (fun l => coeff D h l ξ 1) B (fun k l hl => (b.coefficients hd ht hz k l hl).1)
    (hB.mono fun _ H n => (H n).1),
    uniformFactor b.hm hρ hr (fun n => logCoeff D m h n ξ) (companion D t)
    (fun l => coeff D h l ξ 1) B (fun k l hl => (b.coefficients hd ht hz k l hl).2)
    (hB.mono fun _ H n => (H n).2)⟩

def qnum (q : ℂ) (n : ℕ) := ∑ i ∈ range n, q^i

def W (s : ℂ) (n : ℕ) := s^n / (1-s^n)

def A (D h n : ℕ) (s : ℂ) :=
  ∏ j ∈ range n, ((1-s^(D*j+h))*(1-s^(D*j+(D-h))))/(1-s^(D*j+D))^2

def B (D h n : ℕ) (s : ℂ) :=
  (s^D-1) * ∑ j ∈ range n, (2*W s (D*j+D)-W s (D*j+h)-W s (D*j+(D-h)))

theorem coeff_eq (D h n : ℕ) (ξ : ℂ) (r : ℝ) :
    coeff D h n ξ r = A D h n ((r:ℂ)*ξ) := by
  unfold coeff A ratio raw
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [div_mul_div_comm,sq]

theorem scaled_eq (hz : IsPrimitiveRoot ξ m) (D h n : ℕ) (r : ℝ) :
    logCoeff D m h n ξ r =
      qnum (((r:ℂ)*ξ)^D) m * (A D h n ((r:ℂ)*ξ) * B D h n ((r:ℂ)*ξ)) := by
  let s := (r:ℂ)*ξ
  have H : qnum (s^D) m * (s^D-1) = (r:ℂ)^(D*m)-1 := by
    rw [qnum,geom_sum_mul,← pow_mul]
    unfold s
    rw [mul_pow,pow_mul' ξ,hz.pow_eq_one,one_pow,mul_one]
  rw [logCoeff,coeff_eq,B,mul_left_comm (qnum _ _),← mul_assoc (qnum _ _),H]
  congr 1
  unfold harm
  rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold logTerm raw W
  simp only [div_eq_mul_inv]
  ring

theorem qnum_mod (hm : 1 < m) (hc : m.Coprime D) (hz : IsPrimitiveRoot ξ m)
    (k l : ℕ) : qnum (ξ^D) (k*m+l) = qnum (ξ^D) l := by
  have h : ξ^D ≠ 1 := fun e => by
    have H := Nat.gcd_eq_left ((hz.pow_eq_one_iff_dvd D).mp e)
    have : m.gcd D = 1 := hc
    omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [qnum,qnum,geom_sum_mul,geom_sum_mul,pow_add,pow_mul' (ξ^D) k m,
    ← pow_mul ξ D m,pow_mul' ξ D m,hz.pow_eq_one,one_pow,one_pow,one_mul]

theorem qnum_bound (hm : 1 < m) (hc : m.Coprime D) (hz : IsPrimitiveRoot ξ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n : ℕ,
      ‖qnum (((r:ℂ)*ξ)^D) n‖ ≤ C ∧ ‖(((r:ℂ)*ξ)^D)^n‖ ≤ 1 := by
  obtain ⟨K,hK,hu⟩ := phaseBound (by omega) hz
  refine ⟨2*K,by linarith,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr' hr n
  let q := ((r:ℂ)*ξ)^D
  have hr0 := (show 0 < r from hr).le
  have hd : ¬m ∣ D := fun he => by
    have H := Nat.gcd_eq_left he
    have : m.gcd D = 1 := hc
    omega
  have hq : ‖q‖ < 1 := by
    rw [show ‖q‖ = r^D by
      simp [q,norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega),
        abs_of_nonneg hr0]]
    exact lt_of_le_of_lt (pow_le_of_le_one hr0 (show r < 1 from hr').le
      (fun he => hd (he ▸ dvd_zero m))) hr'
  have hn := pow_le_one₀ (norm_nonneg q) hq.le (n := n)
  rw [← norm_pow] at hn
  refine ⟨?_,hn⟩
  have hne : 1-q ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e,norm_one] at hq; exact lt_irrefl _ hq)
  have he : qnum q n = (1-q^n)/(1-q) := (eq_div_iff hne).mpr (geom_sum_mul_neg q n)
  change ‖qnum q n‖ ≤ _
  rw [he,div_eq_mul_inv,norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
  · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  · unfold q
    rw [mul_pow,← Complex.ofReal_pow]
    exact hu _ hd _ (pow_nonneg hr0 _)

def row (m D : ℕ) (ξ : ℂ) (a z : ℕ → ℝ → ℂ) (n : ℕ) (r : ℝ) :=
  let q := ((r:ℂ)*ξ)^D
  qnum q n * a n r + qnum q m * q^n * z n r

theorem uniformRow {ρ : ℝ} (hm : 1 < m) (hc : m.Coprime D)
    (hz : IsPrimitiveRoot ξ m) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (a z : ℕ → ℝ → ℂ) (v u w : ℕ → ℂ) (P : ℝ)
    (hl : ∀ k l : ℕ, l < m → Tendsto (a (k*m+l)) (𝓝[<] 1) (𝓝 (v k * w l)))
    (hzl : ∀ k l : ℕ, l < m → Tendsto (z (k*m+l)) (𝓝[<] 1) (𝓝 (u k * w l)))
    (hb : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n, ‖a n r‖ ≤ P*(1+n:ℝ) ∧ ‖z n r‖ ≤ P*(1+n:ℝ)) :
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n, row m D ξ a z n r * x^n)
      (fun x => (∑ l ∈ range m, qnum (ξ^D) l * w l * x^l) * ∑' k, v k * (x^m)^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} := by
  obtain ⟨K,hK,hu⟩ := qnum_bound hm hc hz
  apply uniformFactor (by omega : 0 < m) hρ hr _ v (fun j => qnum (ξ^D) j * w j) (2*K*P)
  · intro k l ll
    have qlim : Tendsto (fun r : ℝ => ((r:ℂ)*ξ)^D) (𝓝[<] 1) (𝓝 (ξ^D)) := by
      have hh : Continuous (fun r : ℝ => ((r:ℂ)*ξ)^D) := by fun_prop
      simpa using hh.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
    have hq (n : ℕ) : Tendsto (fun r : ℝ => qnum (((r:ℂ)*ξ)^D) n)
        (𝓝[<] 1) (𝓝 (qnum (ξ^D) n)) :=
      tendsto_finsetSum (range n) (fun j _ => qlim.pow j)
    have H := ((hq (k*m+l)).mul (hl k l ll)).add
      (((hq m).mul (qlim.pow (k*m+l))).mul (hzl k l ll))
    have he := qnum_mod hm hc hz 1 0
    simp [qnum] at he
    rw [qnum_mod hm hc hz k l,show qnum (ξ^D) m = 0 from he,zero_mul,zero_mul,
      add_zero,mul_left_comm] at H
    exact H
  · filter_upwards [hb,hu] with r H U n
    unfold row
    dsimp only
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have hn := (norm_nonneg _).trans (H n).1
    have h1 := mul_le_mul (U n).1 (H n).1 (norm_nonneg _) hK
    have h2 := mul_le_mul (mul_le_mul (U m).1 (U n).2 (norm_nonneg _) hK)
      (H n).2 (norm_nonneg _) (mul_nonneg hK zero_le_one)
    exact (add_le_add h1 h2).trans_eq (by ring)

theorem transformed (hm : 1 < m) (hc : m.Coprime D) (hh : 0 < h) (hd : h < D) :
    ∃! t, Block m D h t ∧ t < D := by
  let f : Fin D → Fin D := fun j => ⟨m*j % D,Nat.mod_lt _ (hh.trans hd)⟩
  have hi : Function.Injective f := by
    intro i j he
    have H : m*i ≡ m*j [MOD D] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.symm H).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨t,he⟩ := Finite.surjective_of_injective hi ⟨h,hd⟩
  have H : m*t ≡ h [MOD D] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hd]
    exact congrArg Fin.val he
  have ht : 0 < t.val := by
    by_contra! h0
    have hz := Nat.eq_zero_of_le_zero h0
    rw [hz,mul_zero] at H
    exact hh.ne (H.eq_of_lt_of_lt (hh.trans hd) hd)
  refine ⟨t.val,⟨⟨by omega,hc,hh,hd.le,ht,t.isLt.le,H⟩,t.isLt⟩,?_⟩
  intro u hu
  exact (Nat.ModEq.cancel_left_of_coprime hc.symm
    (hu.1.residue.trans H.symm)).eq_of_lt_of_lt hu.2 t.isLt

def dividedPoly (D m h : ℕ) (ξ x : ℂ) :=
  ∑ l ∈ range m, qnum (ξ^D) l * coeff D h l ξ 1 * x^l

theorem Block.divided (b : Block m D h t) (hd : h < D) (ht : t < D)
    (hm : 1 < m) (hz : IsPrimitiveRoot ξ m) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n,
      qnum (((r:ℂ)*ξ)^D) n * coeff D h n ξ r * x^n)
      (fun x => dividedPoly D m h ξ x * ∑' k, classical D t k * (x^m)^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} ∧
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n,
      row m D ξ (fun j => logCoeff D m h j ξ) (fun j => coeff D h j ξ) n r * x^n)
      (fun x => dividedPoly D m h ξ x * ∑' k, companion D t k * (x^m)^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} := by
  obtain ⟨P,hP⟩ := b.majorants hd ht hz
  have H := b.coefficients hd ht hz
  constructor
  · have L := uniformRow hm b.cop hz hρ hr (fun j => coeff D h j ξ) (fun _ _ => 0)
      (classical D t) (fun _ => 0) (fun l => coeff D h l ξ 1) P
      (fun k l hl => (H k l hl).1) (by intros; simp)
      (hP.mono fun _ F n => ⟨(F n).1,by simpa using (norm_nonneg _).trans (F n).1⟩)
    simpa [row,dividedPoly] using L
  · exact uniformRow hm b.cop hz hρ hr (fun j => logCoeff D m h j ξ)
      (fun j => coeff D h j ξ) (companion D t) (classical D t) (fun l => coeff D h l ξ 1)
      P (fun k l hl => (H k l hl).2) (fun k l hl => (H k l hl).1)
      (hP.mono fun _ F n => (F n).symm)

end PaperProofs.Orbit
