import PaperProofs.GaussRestriction

noncomputable section
namespace PaperProofs.GaussOverlap
open Filter Topology GaussWeight GaussPeriod GaussClearing GaussComparison
variable {K A : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra K A]
  [CompleteSpace A] [IsDomain A] {u x : A} {p D h : ℕ}

theorem weight_unit (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖) :
    IsUnit (W K u) := by
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (GaussWeight.limit hp hK hnorm hu) 1
    zero_lt_one).exists
  rw [dist_eq_norm] at hn
  let b := scale K A p ^ n * bracket u (p^n)
  let d := algebraMap K A (↑(p^n:ℕ):K) * Ring.inverse (bracket u (p^n))
  obtain ⟨hb,_,hi⟩ := estimates hp hK hu hs (pow_pos hp.pos n)
  have he : b*d = 1 := by
    unfold b d scale
    rw [mul_mul_mul_comm,← map_pow,← map_mul,Nat.cast_pow,← mul_pow,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),one_pow,map_one,
      Ring.mul_inverse_cancel _ hb,one_mul]
  have hd : ‖d‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_algebraMap']
    exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (le_of_eq (mul_inv_cancel₀ (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (pow_pos hp.pos n).ne'))))
  have ht : ‖(b-W K u)*d‖ < 1 := (norm_mul_le _ _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) hd).trans_lt hn)
  have H := (Units.oneSub _ ht).isUnit
  rw [Units.val_oneSub,sub_mul,he,sub_sub_cancel] at H
  exact isUnit_of_mul_isUnit_left H

def shear (p : ℕ) (a : ℕ → K) (γ : K) (z : A) :=
  upper p a γ z * Ring.inverse (W K z)

theorem scalar (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    {γ : K} (hc : a 0 = -(1-1/(p:K))*γ) :
    bracket u p * shear p a γ u = bracket u p * series a u + shear p a γ (time p u 1) := by
  let v := time p u 1
  have hv := disk hu p 1
  have V := weight_unit hp hK hnorm (hv.trans_lt hu)
    ((pow_le_pow_left₀ (norm_nonneg _) hv _).trans_lt hs)
  have U := weight_unit hp hK hnorm hu hs
  have E := (GaussClearing.matrix hp hK hnorm hu ha hj hc).1
  have E₁ := congrArg (fun M => M 0 1) E
  have E₂ := congrArg (fun M => M 1 1) E
  simp [GaussClearing.frame,PaperProofs.K,diag,Matrix.mul_apply,Fin.sum_univ_two] at E₁ E₂
  apply V.mul_left_inj.mp
  rw [add_mul,shear,shear,mul_assoc (upper _ _ _ _),Ring.inverse_mul_cancel _ V,mul_one,
    mul_right_comm (bracket u p),E₂]
  rw [mul_comm (W K u),mul_assoc,mul_assoc, mul_left_comm (W K u),Ring.mul_inverse_cancel _ U,mul_one]
  linear_combination -E₁

def transition (p D h : ℕ) (a : ℕ → K) (γ : K) (u x : A) :=
  value u x D h * U (shear p a γ ((1+u)^D-1))

def frobenius (p D h : ℕ) (a : ℕ → K) (u x : A) :=
  let z := (1+u)^D-1
  value u x D h * PaperProofs.K (bracket z p) (series a z) *
    (value (time p u 1) (x^p) D h)⁻¹

theorem unit (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) (hx : ‖x‖ < 1) (h₀ : u ≠ 0)
    (a : ℕ → K) (γ : K) :
    IsUnit (transition p D h a γ u x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [transition,Matrix.det_mul,show (U (shear p a γ ((1+u)^D-1))).det = 1 by
    simp [U,Matrix.det_fin_two],mul_one]
  have E := evaluated hp hK hu hs hnorm hh hd hc hx h₀
  exact ⟨⟨_,1-x,(mul_comm _ _).trans E,E⟩,rfl⟩

theorem overlap (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) (hx : ‖x‖ < 1) (h₀ : u ≠ 0)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    {γ : K} (hγ : a 0 = -(1-1/(p:K))*γ) :
    frobenius p D h a u x * transition p D h a γ (time p u 1) (x^p) =
      transition p D h a γ u x * diag (bracket ((1+u)^D-1) p) := by
  have H (m : ℕ) : ‖(1+u)^m-1‖ ≤ ‖u‖ := by
    rw [← GaussPeriod.step]
    apply (norm_mul_le _ _).trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
      pow_bound ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le hu.le)) i
  have hv := disk hu p 1
  have ht : time p u 1 ≠ 0 := by
    rw [time,pow_one,← GaussPeriod.step]
    exact mul_ne_zero h₀ (estimates hp hK hu hs hp.pos).1.ne_zero
  have hx' : ‖x^p‖ < 1 := (_root_.norm_pow_le _ _).trans_lt
    (pow_lt_one₀ (norm_nonneg _) hx hp.ne_zero)
  have E := evaluated hp hK (hv.trans_lt hu)
    ((pow_le_pow_left₀ (norm_nonneg _) hv _).trans_lt hs) hnorm hh hd hc hx' ht
  have V : IsUnit (value (time p u 1) (x^p) D h).det :=
    ⟨⟨_,1-x^p,(mul_comm _ _).trans E,E⟩,rfl⟩
  let z := (1+u)^D-1
  have hy := scalar hp hK hnorm ((H D).trans_lt hu)
    ((pow_le_pow_left₀ (norm_nonneg _) (H D) _).trans_lt hs) ha hj hγ
  have T : PaperProofs.K (bracket z p) (series a z) * U (shear p a γ (time p z 1)) =
      U (shear p a γ z) * diag (bracket z p) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PaperProofs.K,U,diag,Matrix.mul_apply,Fin.sum_univ_two]
    unfold z
    linear_combination -hy
  have eq : (1+time p u 1)^D-1 = time p z 1 := by simp [z,time,← pow_mul,Nat.mul_comm D p]
  rw [frobenius,transition,transition,eq,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_right _ _ V,Matrix.mul_assoc,T,Matrix.mul_assoc]

theorem shear_map {B : Type*} [NormedCommRing B] [NormedAlgebra K B]
    (f : A →ₐ[K] B) (hf : Continuous f) (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2) (γ : K) :
    f (shear p a γ u) = shear p a γ (f u) := by
  have hU := weight_unit hp hK hnorm hu hs
  have hU' := hU.map f
  have h01 := GaussRestriction.cleared_map f hf hp hK hnorm hu ha hj γ 0 1
  have h11 := GaussRestriction.cleared_map f hf hp hK hnorm hu ha hj γ 1 1
  simp only [GaussClearing.frame, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h11
  have hinv : f (Ring.inverse (W K u)) = Ring.inverse (W K (f u)) := by
    rw [← h11]
    apply hU'.mul_right_inj.mp
    rw [← map_mul, Ring.mul_inverse_cancel _ hU, map_one, Ring.mul_inverse_cancel _ hU']
  rw [shear, map_mul, h01, hinv, shear]

theorem transition_map {B : Type*} [NormedCommRing B] [NormedAlgebra K B]
    (f : A →ₐ[K] B) (hf : Continuous f) (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) (hx : ‖x‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2) (γ : K) (i j : Fin 2) :
    f (transition p D h a γ u x i j) = transition p D h a γ (f u) (f x) i j := by
  have hD : ‖(1+u)^D-1‖ ≤ ‖u‖ := by
    rw [← GaussPeriod.step]
    apply (norm_mul_le _ _).trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ =>
      pow_bound ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le hu.le)) k
  have hP := GaussRestriction.period_map f hf hp hK hu hs hnorm hh hd hc hx
  have hS := shear_map f hf hp hK hnorm (hD.trans_lt hu)
    ((pow_le_pow_left₀ (norm_nonneg _) hD _).trans_lt hs) ha hj γ
  have hmap : f ((1+u)^D - 1) = (1 + f u)^D - 1 := by simp
  rw [hmap] at hS
  fin_cases i <;> fin_cases j <;>
    simp [transition, U, Matrix.mul_apply, Fin.sum_univ_two, hP, hS]

end PaperProofs.GaussOverlap
