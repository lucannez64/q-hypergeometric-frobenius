import PaperProofs.InitialDisk
import PaperProofs.PoleClearingAndObstructions
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Filter Topology
namespace PaperProofs.InitialDisk
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [CharZero F] [CompleteSpace F] {p : ℕ}

def matrix (p : ℕ) (H : F → F) (x : F) : M F := !![1,H x;0,weight p x]

/-- Matrix equation even where the cyclotomic factor vanishes. -/
theorem frame_equation (hp : p.Prime) (hF : ‖(p:F)‖ < 1)
    (H c : F → F) (he : ∀ u, ‖u‖ < 1 → H u = weight p u * c u + H (sigma p u) / (p:F))
    {u : F} (hu : ‖u‖ < 1) :
    K (qnum p (1+u)) (c u) * matrix p H (sigma p u) = matrix p H u * diag (p:F) ∧
    (matrix p H u).det = weight p u := by
  have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hw : qnum p (1+u) * weight p (sigma p u) = (p:F) * weight p u := by
    change d p u * weight p ((1+u)^p-1) = _
    rw [weight_shift hp hF hu]
    field_simp
  refine ⟨?_,by simp [matrix,Matrix.det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K,diag,matrix,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [he u hu]
    field_simp
    linear_combination c u * hw
  · rw [hw,mul_comm]

theorem slope_unit (hp : p.Prime) (hF : ‖(p:F)‖ < 1) {v : F}
    (hv : ‖v‖ < 1) (hw : weight p v = 0) :
    dslope (weight p) v v ≠ 0 := by
  obtain ⟨h,hn⟩ := simple_zero hp hF hv hw
  rw [dslope_same]
  have H : HasDerivAt (weight p) (1/(v*(1+v))) v := by
    rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
    exact h
  exact H.deriv.symm ▸ hn

/-- B F^k on the basis e₀, (γ,1)/(x-v), with the analytic value
filled in at v. -/
def modified (p k : ℕ) (H : F → F) (v x : F) : M F :=
  !![1,(p:F)^k * dslope H v x;0,(p:F)^k * dslope (weight p) v x]

def basis (γ v x : F) : M F := !![1,γ/(x-v);0,1/(x-v)]

theorem modification (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (H : F → F) {v : F} (hv : ‖v‖ < 1) (hw : weight p v = 0) (hH : AnalyticAt F H v)
    (γ : F) (k : ℕ) (hb : H v = -γ / (p:F)^k) :
    (∀ x ≠ v, modified p k H v x = matrix p H x * diag (p:F)^k * basis γ v x) ∧
    (∀ i j, AnalyticAt F (fun x => modified p k H v x i j) v) ∧
    (modified p k H v v).det ≠ 0 ∧
    ∀ᶠ x in 𝓝 v, (modified p k H v x).det ≠ 0 := by
  have hn := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero : (p:F) ≠ 0)
  have ha := (weight_analytic hp hF hnorm v hv).dslope v
  have hd : (modified p k H v v).det ≠ 0 := by
    simpa [modified,Matrix.det_fin_two] using mul_ne_zero hn (slope_unit hp hF hv hw)
  refine ⟨?_,?_,hd,?_⟩
  · intro x hx
    rw [diag_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [modified,basis,matrix,diag,Matrix.mul_apply,Fin.sum_univ_two,dslope_of_ne _ hx,
        slope_def_field,hb,hw]
    all_goals field_simp
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [modified]
    all_goals first | exact analyticAt_const | exact analyticAt_const.fun_mul (hH.dslope v) | exact analyticAt_const.fun_mul ha
  · have hh : ContinuousAt (fun x => (modified p k H v x).det) v := by
      simp [modified,Matrix.det_fin_two]
      exact continuousAt_const.mul ha.continuousAt
    exact hh.eventually (isOpen_ne.mem_nhds hd)

theorem pole (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (H : F → F) {v : F} (hv : ‖v‖ < 1) (hw : weight p v = 0)
    (hH : AnalyticAt F H v) (hn : H v ≠ 0) :
    ∃ U : F → F, AnalyticAt F U v ∧ U v ≠ 0 ∧
      ∀ᶠ x in 𝓝[≠] v, H x / weight p x = U x / (x-v) := by
  have ha := (weight_analytic hp hF hnorm v hv).dslope v
  have hu := slope_unit hp hF hv hw
  refine ⟨fun x => H x / dslope (weight p) v x,hH.div ha hu,div_ne_zero hn hu,?_⟩
  filter_upwards with x
  have e := sub_smul_dslope (weight p) v x
  rw [smul_eq_mul,hw,sub_zero] at e
  rw [← e,div_div,mul_comm]

def remainder (p : ℕ) (H : F → F) (γ u : F) (n : ℕ) :=
  u / orbit p u n * (H (orbit p u n) / weight p (orbit p u n) + γ)

def correction (p : ℕ) (c : F → F) (γ : F) (n : ℕ) (u : F) :=
  u / orbit p u n * (c (orbit p u n) + γ * (1-1/d p (orbit p u n)))

theorem telescope (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (γ : F) (H c : F → F)
    (he : ∀ u, ‖u‖ < 1 → H u = weight p u * c u + H (sigma p u) / (p:F))
    {u : F} (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:F)‖) :
    ∀ n, correction p c γ n u = remainder p H γ u n - remainder p H γ u (n+1) := by
  by_cases hn : u = 0
  · simp [hn,correction,remainder]
  let f := fun x => H x / weight p x
  let t (n : ℕ) := u / orbit p u n * (f (orbit p u n)+γ)
  have hp0 : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn' (n : ℕ) : ‖orbit p u n‖ ≤ ‖u‖ :=
    (norm_orbit hp hF hu hs n).trans_le
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hF.le))
  have hw (n : ℕ) : weight p (orbit p u n) ≠ 0 := by
    have H' := (small_weight hp hF ((hn' n).trans_lt hu)
      ((pow_le_pow_left₀ (norm_nonneg _) (hn' n) _).trans_lt hs)).2
    exact norm_ne_zero_iff.mp (H'.trans_ne one_ne_zero)
  have eq (n : ℕ) : u / orbit p u n *
      (c (orbit p u n) + γ * (1-1/d p (orbit p u n))) = t n - t (n+1) := by
    let x := orbit p u n
    have hx : ‖x‖ < 1 := (hn' n).trans_lt hu
    have hx0 : x ≠ 0 := sub_ne_zero.mpr (no_torsion hp hF hu hs hn (pow_ne_zero _ hp.ne_zero))
    have hx1 : orbit p u (n+1) = sigma p x := by
      unfold x
      rw [sigma,orbit,orbit,add_sub_cancel,pow_succ,pow_mul]
    have hy := hw (n+1)
    rw [hx1] at hy
    have hdx : d p x ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_d hp hx ((pow_le_pow_left₀ (norm_nonneg _) (hn' n) _).trans_lt hs)]
      exact norm_ne_zero_iff.mpr hp0
    have hstep : f x = c x + f (sigma p x) / d p x := by
      have hw' : weight p x = d p x / (p:F) * weight p (sigma p x) := weight_shift hp hF hx
      unfold f
      rw [he x hx,hw']
      field_simp
    change u / x * (c x + γ * (1-1/d p x)) = u / x * (f x + γ) - t (n+1)
    rw [hstep,show t (n+1) = u / (x * d p x) * (f (sigma p x)+γ) by
      unfold t; rw [hx1,step]; rfl]
    field_simp
    ring
  exact eq

/-- The normalized analytic solution agrees with the actual series in §6.
No estimate on the Taylor remainder is a hypothesis. -/
theorem shear_sum (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (γ : F) (H c : F → F) (h0 : H 0 = -γ) (hd : HasDerivAt H (γ/2) 0)
    (he : ∀ u, ‖u‖ < 1 → H u = weight p u * c u + H (sigma p u) / (p:F))
    {u : F} (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:F)‖) :
    HasSum (fun n => u / orbit p u n *
      (c (orbit p u n) + γ * (1-1/d p (orbit p u n)))) (H u / weight p u + γ) := by
  by_cases hn : u = 0
  · simp [hn,h0,weight_zero p hp]
  have hw0 : weight p (0:F) ≠ 0 := by rw [weight_zero p hp]; exact one_ne_zero
  let f := fun x => H x / weight p x
  have hf : HasDerivAt f 0 0 := by
    have hh := hd.div (weight_jet hp hF hnorm) hw0
    rw [weight_zero p hp,h0,show γ/2*1 - -γ*(-1/2) = 0 by ring,zero_div] at hh
    exact hh
  have hf0 : f 0 = -γ := by simp [f,h0,weight_zero p hp]
  have ho : Tendsto (orbit p u) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp_rw [norm_orbit hp hF hu hs]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hF).const_mul ‖u‖
    · exact Eventually.of_forall (fun n => sub_ne_zero.mpr
        (no_torsion hp hF hu hs hn (pow_ne_zero n hp.ne_zero)))
  let t (n : ℕ) := u / orbit p u n * (f (orbit p u n)+γ)
  have ht : Tendsto t atTop (𝓝 0) := by
    have ht' := (hf.tendsto_slope.comp ho).const_mul u
    rw [mul_zero] at ht'
    exact ht'.congr (fun n => by
      simp only [Function.comp_apply,slope_def_field,hf0,sub_zero,sub_neg_eq_add,t]; ring)
  change HasSum (fun n => correction p c γ n u) _
  simp_rw [telescope hp hF γ H c he hu hs]
  change HasSum (fun n => t n - t (n+1)) _
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have sm : Summable (fun n => t n - t (n+1)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    simpa [Function.comp_def] using ht.sub ht'
  have heq : t 0 = H u / weight p u + γ := by simp [t,orbit,hn,f]
  have HL := sm.hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub',heq] at HL
  have L := ht.const_sub (H u / weight p u + γ)
  rw [sub_zero] at L
  exact (tendsto_nhds_unique HL L) ▸ sm.hasSum

/-- Combined scalar and matrix comparison on field-valued disks. No assumed
solution, continuation, torsion values, or simple-zero hypotheses. -/
theorem analytic_frame (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (γ : F) (c : F → F) (hc : AnalyticOnNhd F c {u | ‖u‖ < 1})
    (hj : deriv c 0 = c 0/2) (hc0 : c 0 = -(1-1/(p:F))*γ) :
    ∃ H : F → F, AnalyticOnNhd F H {u | ‖u‖ < 1} ∧ H 0 = -γ ∧
      ∀ u, ‖u‖ < 1 →
        K (qnum p (1+u)) (c u) * matrix p H (sigma p u) = matrix p H u * diag (p:F) ∧
        (matrix p H u).det = weight p u ∧
        (‖u‖^(p-1) < ‖(p:F)‖ → HasSum (fun n => u / orbit p u n *
          (c (orbit p u n) + γ * (1-1/d p (orbit p u n)))) (H u / weight p u + γ)) ∧
        ∀ k : ℕ, 0 < k → (1+u)^(p^k) = 1 → (∀ j < k, (1+u)^(p^j) ≠ 1) →
          H u = -γ / (p:F)^k ∧ weight p u = 0 ∧
          (∀ x ≠ u, modified p k H u x = matrix p H x * diag (p:F)^k * basis γ u x) ∧
          (∀ i j, AnalyticAt F (fun x => modified p k H u x i j) u) ∧
          (modified p k H u u).det ≠ 0 ∧
          ∀ᶠ x in 𝓝 u, (modified p k H u x).det ≠ 0 := by
  obtain ⟨H,hH,he,h0,hd,_⟩ := normalized hp hF hnorm γ c hc hj hc0
  refine ⟨H,hH,h0,?_⟩
  intro u hu
  obtain ⟨eq,det⟩ := frame_equation hp hF H c he hu
  refine ⟨eq,det,shear_sum hp hF hnorm γ H c h0 hd he hu,?_⟩
  intro k hk heq hm
  have hn := hm 0 hk
  simp at hn
  have hw := (weight_limit hp hF hu).2.mpr ⟨hn,k,heq⟩
  have h := fibers hp hF γ H c hc0 he hu k heq hm
  exact ⟨h,hw,modification hp hF hnorm H hu hw (hH u hu) γ k h⟩

/-- A summable majorant independent of u on every closed initial disk. -/
theorem normal_disk (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (γ : F) (H c : F → F) (h0 : H 0 = -γ) (hd : HasDerivAt H (γ/2) 0)
    (ha : AnalyticAt F H 0)
    (he : ∀ u, ‖u‖ < 1 → H u = weight p u * c u + H (sigma p u) / (p:F))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hs : r^(p-1) < ‖(p:F)‖) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ n in atTop, ∀ u : F, ‖u‖ ≤ r →
      ‖correction p c γ n u‖ ≤ b n := by
  have hw0 : weight p (0:F) ≠ 0 := by rw [weight_zero p hp]; exact one_ne_zero
  let f := fun x => H x / weight p x
  have hf : HasDerivAt f 0 0 := by
    have hh := hd.div (weight_jet hp hF hnorm) hw0
    rw [weight_zero p hp,h0,show γ/2*1 - -γ*(-1/2) = 0 by ring,zero_div] at hh
    exact hh
  have hf0 : f 0 = -γ := by simp [f,h0,weight_zero p hp]
  have hfa : AnalyticAt F f 0 := ha.div (weight_analytic hp hF hnorm 0 (by simp)) hw0
  let g := dslope (dslope f 0) 0
  have hg : ContinuousAt g 0 := ((hfa.dslope 0).dslope 0).continuousAt
  let C := ‖g 0‖ + 1
  obtain ⟨δ,hδ,hg'⟩ := Metric.eventually_nhds_iff.mp
    (hg.norm.eventually (gt_mem_nhds (show ‖g 0‖ < C by unfold C; linarith)))
  let b := fun n : ℕ => r * (r * ‖(p:F)‖^n) * C
  have hb : Summable b :=
    (((summable_geometric_of_lt_one (norm_nonneg _) hF).mul_left r).mul_left r).mul_right C
  refine ⟨fun n => b n + b (n+1),hb.add ((summable_nat_add_iff 1).mpr hb),?_⟩
  have ev : ∀ᶠ n : ℕ in atTop, ∀ u : F, ‖u‖ ≤ r → ‖remainder p H γ u n‖ ≤ b n := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hF).const_mul r
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn u hu
    let x := orbit p u n
    have hx : ‖x‖ ≤ r * ‖(p:F)‖^n :=
      (norm_orbit hp hF (hu.trans_lt hr1) ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans_lt hs) n).trans_le
        (mul_le_mul_of_nonneg_right hu (by positivity))
    have hgx : ‖g x‖ < C := hg' (by rw [dist_zero_right]; exact hx.trans_lt hn)
    have hrem : remainder p H γ u n = u * x * g x := by
      change u / x * (f x + γ) = _
      by_cases h : x = 0
      · simp [h]
      have h1 := sub_smul_dslope f 0 x
      have h2 := sub_smul_dslope (dslope f 0) 0 x
      simp only [sub_zero,smul_eq_mul,hf0,sub_neg_eq_add,dslope_same,hf.deriv] at h1 h2
      rw [← h1,← h2]
      unfold g
      field_simp
    rw [hrem,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul hu hx (norm_nonneg _) hr) hgx.le (norm_nonneg _) (by positivity)
  filter_upwards [ev,(tendsto_add_atTop_nat 1).eventually ev] with n h h' u hu
  rw [telescope hp hF γ H c he (hu.trans_lt hr1) ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans_lt hs)]
  exact (norm_sub_le _ _).trans (add_le_add (h u hu) (h' u hu))

end PaperProofs.InitialDisk

