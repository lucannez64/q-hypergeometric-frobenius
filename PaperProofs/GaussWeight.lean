import PaperProofs.GaussPeriod

noncomputable section
namespace PaperProofs.GaussWeight
open Filter Topology Finset GaussPeriod InitialDisk IsUltrametricDist
variable {K A : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra K A]
  [CompleteSpace A] [IsDomain A] {u : A} {p : ℕ}

def time (p : ℕ) (u : A) (n : ℕ) := (1+u)^(p^n)-1

def series (a : ℕ → K) (u : A) := ∑' i : ℕ, algebraMap K A (a i) * u^i

def logCoeff (K : Type*) [Field K] (i : ℕ) := (-1:K)^i / ((i:K)+1)

def W (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K A] (u : A) :=
  series (logCoeff K) u

def scale (K : Type*) [NontriviallyNormedField K] (A : Type*) [NormedCommRing A]
    [NormedAlgebra K A] (p : ℕ) := algebraMap K A (p:K)⁻¹

omit [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A] [IsUltrametricDist K] in
theorem approx (hp : p.Prime) (u : A) (n : ℕ) :
    scale K A p ^ n * bracket u (p^n) =
      series (fun j => (((p^n-1).choose j : ℕ):K) / ((j:K)+1)) u := by
  have hn := pow_pos hp.pos n
  have hpn := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero : (p:K) ≠ 0)
  rw [scale,← map_pow,GaussPeriod.expand,mul_sum,series,tsum_eq_sum (s := range (p^n))]
  · apply sum_congr rfl
    intro j _
    have hj : (j:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have e := Nat.add_one_mul_choose_eq (p^n-1) j
    rw [Nat.sub_add_cancel hn] at e
    have h := congrArg (fun a : ℕ => (a:K)) e
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
    rw [mul_comm (u^j),← mul_assoc,← map_natCast (algebraMap K A),← map_mul]
    congr 2
    rw [inv_pow]
    field_simp
    linear_combination -h
  · intro j hj
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : p^n-1 < j),Nat.cast_zero,zero_div,map_zero,zero_mul]

omit [IsUltrametricDist A] in
theorem limit (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) :
    Tendsto (fun n => scale K A p ^ n * bracket u (p^n)) atTop (𝓝 (W K u)) := by
  simp_rw [approx hp,W,series]
  apply tendsto_tsum_of_dominated_convergence (Analytic.linearMajorant 1 ‖u‖ (norm_nonneg _) hu)
  · intro j
    exact (((continuous_algebraMap K A).tendsto _).comp
      ((choose_limit hp hK j).div_const _)).mul_const _
  · apply Eventually.of_forall
    intro n j
    apply (norm_mul_le _ _).trans
    rw [norm_algebraMap',norm_div,one_mul]
    apply mul_le_mul _ (_root_.norm_pow_le _ _) (norm_nonneg _) (by positivity)
    rw [div_eq_mul_inv]
    apply (mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)).trans
    simpa [add_comm] using inverse_integer hp hK hnorm (j+1) (Nat.succ_pos j)

omit [CompleteSpace A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] in
theorem next_time (p : ℕ) (u : A) (n : ℕ) :
    time p (time p u 1) n = time p u (n+1) := by
  simp [time,← pow_mul,pow_succ']

omit [CompleteSpace A] [IsDomain A] in
theorem disk (hu : ‖u‖ < 1) (p n : ℕ) : ‖time p u n‖ ≤ ‖u‖ := by
  rw [time,← GaussPeriod.step]
  apply (norm_mul_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    pow_bound ((norm_add_le_max _ _).trans (max_le norm_one.le hu.le)) i

omit [IsUltrametricDist A] in
theorem coord (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) :
    Tendsto (fun n => scale K A p ^ n * time p u n) atTop (𝓝 (u * W K u)) := by
  refine ((limit hp hK hnorm hu).const_mul u).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [time,← GaussPeriod.step,mul_left_comm]

theorem shift (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) :
    scale K A p * (time p u 1 * W K (time p u 1)) = u * W K u := by
  have H := (coord hp hK hnorm ((disk hu p 1).trans_lt hu)).const_mul (scale K A p)
  apply tendsto_nhds_unique H
  refine ((tendsto_add_atTop_iff_nat 1).mpr (coord hp hK hnorm hu)).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [next_time,pow_succ',mul_assoc]

omit [IsUltrametricDist A] in
theorem decay (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖time p u n‖ ≤ C * ‖(p:K)‖^n := by

  have H := (coord hp hK hnorm hu).norm
  obtain ⟨M,hM⟩ := H.bddAbove_range
  refine ⟨M,(norm_nonneg _).trans (hM (Set.mem_range_self 0)),fun n => ?_⟩
  have E : scale K A p * (p:A) = 1 := by
    rw [scale,← map_natCast (algebraMap K A),← map_mul,inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr hp.ne_zero),map_one]
  calc
    _ = ‖(scale K A p ^ n * time p u n) * (p:A)^n‖ := by
      rw [mul_right_comm,← mul_pow,E,one_pow,one_mul]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul (hM (Set.mem_range_self n))
      (by rw [← norm_algebraMap' A,map_natCast]; exact _root_.norm_pow_le _ _)
      (norm_nonneg _) ((norm_nonneg _).trans (hM (Set.mem_range_self 0))))

omit [IsUltrametricDist A] in
theorem tends_zero (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) :
    Tendsto (time p u) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := decay hp hK hnorm hu
  apply squeeze_zero_norm hC
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hK).const_mul C

/-- Radius at least one, in the coefficient formulation. -/
def DiskSeries (a : ℕ → K) :=
  ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n => ‖a n‖ * r^n) atTop (𝓝 0)

omit [CharZero K] [IsUltrametricDist K] in
theorem linear {a : ℕ → K} (S : ℝ) (ha : ∀ i : ℕ, ‖a i‖ ≤ S*(1+i : ℝ)) :
    DiskSeries a := by
  intro r hr hr'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Analytic.linearMajorant S r hr.le hr').tendsto_atTop_zero (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (ha n) (by positivity))

omit [CharZero K] [IsUltrametricDist K] in
theorem shifted {a : ℕ → K} (ha : DiskSeries a) (k : ℕ) :
    DiskSeries (fun i => a (i+k)) := by
  intro r hr hr'
  have H := ((tendsto_add_atTop_iff_nat k).mpr (ha r hr hr')).div_const (r^k)
  simpa only [zero_div,pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero k hr.ne')] using H

omit [CharZero K] [IsUltrametricDist K] in
theorem majorant {a : ℕ → K} (ha : DiskSeries a) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun n => ‖a n‖ * r^n := by
  obtain ⟨s,hs,hs'⟩ := exists_between hr'
  have hs₀ := hr.trans_lt hs
  obtain ⟨M,hM⟩ := (ha s hs₀ hs').bddAbove_range
  refine ((summable_geometric_of_lt_one (div_nonneg hr hs₀.le)
    ((div_lt_one hs₀).mpr hs)).mul_left M).of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  have H := mul_le_mul_of_nonneg_right (hM (Set.mem_range_self n))
    (pow_nonneg (div_nonneg hr hs₀.le) n)
  simpa only [div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero n hs₀.ne')] using H

omit [IsDomain A] [IsUltrametricDist A] [IsUltrametricDist K] [CharZero K] in
theorem converges {a : ℕ → K} (ha : DiskSeries a) (hu : ‖u‖ < 1) :
    Summable fun i => algebraMap K A (a i) * u^i := by
  refine Summable.of_norm_bounded (majorant ha (norm_nonneg _) hu) ?_
  intro i
  apply (norm_mul_le _ _).trans
  rw [norm_algebraMap']
  exact mul_le_mul_of_nonneg_left (_root_.norm_pow_le _ _) (norm_nonneg _)

omit [IsDomain A] [IsUltrametricDist A] [IsUltrametricDist K] [CharZero K] in
theorem split (a : ℕ → K) (ha : DiskSeries a) (hu : ‖u‖ < 1) :
    series a u = algebraMap K A (a 0) + algebraMap K A (a 1) * u +
      u^2 * series (fun i => a (i+2)) u := by
  have H := converges ha hu
  have H' := converges (shifted ha 2) hu
  rw [series,← H.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one,
    pow_zero,mul_one,pow_one,series,← H'.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [pow_add]
  ring

omit [IsDomain A] [IsUltrametricDist A] [IsUltrametricDist K] [CharZero K] in
theorem tail_limit (a : ℕ → K) (ha : DiskSeries a)
    {v : ℕ → A} (hz : Tendsto v atTop (𝓝 0)) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hv : ∀ n, ‖v n‖ ≤ r) :
    Tendsto (fun n => series (fun i => a (i+2)) (v n)) atTop
      (𝓝 (series (fun i => a (i+2)) (0:A))) := by
  unfold series
  apply tendsto_tsum_of_dominated_convergence (majorant (shifted ha 2) hr hr')
  · intro j
    exact (hz.pow j).const_mul _
  · apply Eventually.of_forall
    intro n j
    apply (norm_mul_le _ _).trans
    rw [norm_algebraMap']
    exact mul_le_mul_of_nonneg_left ((_root_.norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hv n) j)) (norm_nonneg _)

end PaperProofs.GaussWeight
