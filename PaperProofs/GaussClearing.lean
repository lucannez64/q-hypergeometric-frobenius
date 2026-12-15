import PaperProofs.GaussWeight

noncomputable section
namespace PaperProofs.GaussClearing
open Filter Topology GaussWeight
variable {K A : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra K A]
  [CompleteSpace A] [IsDomain A] {u : A} {p : ℕ}

def forcing (a : ℕ → K) (z : A) := W K z * series a z - algebraMap K A (a 0)

def tail (a : ℕ → K) (z : A) := series (fun i => a (i+2)) z

def remainder (a : ℕ → K) (z : A) :=
  let b := logCoeff K
  let c := algebraMap K A
  tail b z * (c (a 0) + c (a 1) * z) + c (b 1) * c (a 1) +
    (1 + c (b 1) * z + z^2 * tail b z) * tail a z

omit [CharZero K] [CompleteSpace A] [IsDomain A] [IsUltrametricDist A] [NormOneClass A] in
theorem log_bound (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (i : ℕ) : ‖logCoeff K i‖ ≤ 1*(1+i : ℝ) := by
  rw [logCoeff,norm_div,norm_pow,norm_neg,norm_one,one_pow,one_div,one_mul]
  simpa [add_comm] using InitialDisk.inverse_integer hp hK hnorm (i+1) (Nat.succ_pos i)

omit [IsDomain A] [IsUltrametricDist A] in
theorem cancel (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2) :
    forcing a u = u^2 * remainder a u := by
  have E : algebraMap K A (a 1) + algebraMap K A (logCoeff K 1) * algebraMap K A (a 0) = 0 := by
    rw [← map_mul,← map_add,hj,show a 0 / 2 + logCoeff K 1 * a 0 = 0 by
      simp [logCoeff]; ring,map_zero]
  rw [forcing,W,GaussWeight.split _ (linear _ (log_bound hp hK hnorm)) hu,GaussWeight.split _ ha hu,
    show logCoeff K 0 = 1 by simp [logCoeff],map_one]
  unfold remainder tail
  dsimp only
  linear_combination u*E

theorem limit (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) :
    Tendsto (fun n => remainder a (time p u n)) atTop (𝓝 (remainder a (0:A))) := by
  have hz := tends_zero hp hK hnorm hu
  have ha' : Tendsto (fun n => tail a (time p u n)) atTop (𝓝 (tail a (0:A))) :=
    tail_limit _ ha hz (norm_nonneg _) hu (disk hu p)
  have hb' : Tendsto (fun n => tail (logCoeff K) (time p u n)) atTop
      (𝓝 (tail (logCoeff K) (0:A))) :=
    tail_limit _ (linear _ (log_bound hp hK hnorm)) hz (norm_nonneg _) hu (disk hu p)
  unfold remainder
  dsimp only
  exact ((hb'.mul ((hz.const_mul _).const_add _)).add_const _).add
    ((((hz.const_mul _).const_add _).add ((hz.pow 2).mul hb')).mul ha')

def summand (p : ℕ) (a : ℕ → K) (z : A) (n : ℕ) :=
  scale K A p ^ n * forcing a (time p z n)

theorem normal (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2) :
    Summable fun n => ‖summand p a u n‖ := by
  obtain ⟨C,hC⟩ := (((coord hp hK hnorm hu).pow 2).mul (limit hp hK hnorm hu ha)).norm.bddAbove_range
  have E : (p:A) * scale K A p = 1 := by
    rw [scale,← map_natCast (algebraMap K A),← map_mul,mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr hp.ne_zero),map_one]
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hK).mul_right C).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro n
  have ht := (disk hu p n).trans_lt hu
  rw [summand,cancel hp hK hnorm ht ha hj]
  have e : scale K A p ^ n * (time p u n ^ 2 * remainder a (time p u n)) =
      (p:A)^n * ((scale K A p ^ n * time p u n)^2 * remainder a (time p u n)) := by
    conv => lhs; rw [← one_mul (scale K A p ^ n),← one_pow n (M:=A),← E,mul_pow]
    ring
  rw [e]
  apply (norm_mul_le _ _).trans
  exact mul_le_mul (by rw [← norm_algebraMap' A,map_natCast]; exact _root_.norm_pow_le _ _)
    (hC (Set.mem_range_self n)) (norm_nonneg _) (by positivity)

def upper (p : ℕ) (a : ℕ → K) (γ : K) (z : A) :=
  -algebraMap K A γ + algebraMap K A (γ/2) * (z * W K z) + ∑' n, summand p a z n

theorem equation (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    {γ : K} (hc : a 0 = -(1-1/(p:K))*γ) :
    upper p a γ u = W K u * series a u + scale K A p * upper p a γ (time p u 1) := by
  have H := (normal hp hK hnorm hu ha hj).of_norm
  have G := (normal hp hK hnorm ((disk hu p 1).trans_lt hu) ha hj).of_norm
  have T : (∑' n, summand p a u (n+1)) = scale K A p * ∑' n, summand p a (time p u 1) n := by
    rw [← G.tsum_mul_left]
    apply tsum_congr
    intro n
    rw [summand,summand,next_time,pow_succ',mul_assoc]
  have Z : summand p a u 0 = W K u * series a u -
      (-(1-scale K A p)*algebraMap K A γ) := by
    simp [summand,forcing,time,hc,one_div,scale]
  rw [upper,upper,H.tsum_eq_zero_add,T,Z]
  linear_combination -(algebraMap K A (γ/2)) * (GaussWeight.shift hp hK hnorm hu)

def frame (p : ℕ) (a : ℕ → K) (γ : K) (z : A) : M A :=
  !![1,upper p a γ z;0,W K z]

theorem matrix (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    {γ : K} (hc : a 0 = -(1-1/(p:K))*γ) :
    PaperProofs.K (GaussPeriod.bracket u p) (series a u) * frame p a γ (time p u 1) =
      frame p a γ u * diag (p:A) ∧ (frame p a γ u).det = W K u := by
  have E : (p:A) * scale K A p = 1 := by
    rw [scale,← map_natCast (algebraMap K A),← map_mul,mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr hp.ne_zero),map_one]
  have hw : GaussPeriod.bracket u p * W K (time p u 1) = (p:A)*W K u := by
    by_cases h : u = 0
    · simp [h,time,GaussPeriod.bracket]
    have H := congrArg (fun z => (p:A)*z) (GaussWeight.shift hp hK hnorm hu)
    change (p:A) * (scale K A p * (time p u 1 * W K (time p u 1))) = (p:A)*(u*W K u) at H
    rw [← mul_assoc,E,one_mul] at H
    apply mul_left_cancel₀ h
    rw [← mul_assoc,GaussPeriod.step,show (1+u)^p-1 = time p u 1 by simp [time],H]
    ring
  refine ⟨?_,by simp [frame,Matrix.det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PaperProofs.K,diag,frame,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [equation hp hK hnorm hu ha hj hc]
    linear_combination series a u * hw - upper p a γ (time p u 1) * E
  · rw [hw,mul_comm]

omit [IsDomain A] [IsUltrametricDist A] [IsUltrametricDist K] [CharZero K] [CompleteSpace A]
  [NormOneClass A] in
theorem origin (a : ℕ → K) (p : ℕ) (γ : K) :
    upper p a γ (0:A) = -algebraMap K A γ := by
  have H (b : ℕ → K) : series b (0:A) = algebraMap K A (b 0) := by
    rw [series,tsum_eq_single 0,pow_zero,mul_one]
    intro n hn
    rw [zero_pow hn,mul_zero]
  simp [upper,summand,time,forcing,W,H,logCoeff]

end PaperProofs.GaussClearing
