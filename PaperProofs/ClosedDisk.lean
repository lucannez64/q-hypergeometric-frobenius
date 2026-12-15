import PaperProofs.AnalyticFrame
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
namespace PaperProofs.ClosedDisk
open InitialDisk Filter Topology Polynomial FormalMultilinearSeries
open scoped NNReal ENNReal

variable {F : Type*} [NontriviallyNormedField F] {f g : F → F} {r : ℝ}

def Approx (r : ℝ) (f : F → F) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial F, ∀ z : F, ‖z‖ ≤ r → ‖f z - P.eval z‖ < ε

theorem poly_bound (P : Polynomial F) (hr : r < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : F, ‖z‖ ≤ r → ‖P.eval z‖ ≤ B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    refine ⟨A+B,by positivity,fun z hz => ?_⟩
    rw [eval_add]
    exact (norm_add_le _ _).trans (add_le_add (hp _ hz) (hq _ hz))
  | monomial n a =>
    refine ⟨‖a‖+1,by positivity,fun z hz => ?_⟩
    rw [eval_monomial,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (hz.trans hr.le))).trans (by linarith)

theorem polynomial (P : Polynomial F) : Approx r (fun z => P.eval z) :=
  fun ε hε => ⟨P,fun _ _ => by simpa⟩

theorem Approx.add (hf : Approx r f) (hg : Approx r g) : Approx r (fun z => f z+g z) := by
  intro ε hε
  obtain ⟨P,hP⟩ := hf _ (half_pos hε)
  obtain ⟨Q,hQ⟩ := hg _ (half_pos hε)
  refine ⟨P+Q,fun z hz => ?_⟩
  rw [eval_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (by linarith [hP z hz,hQ z hz])

theorem Approx.mul (hf : Approx r f) (hg : Approx r g) (hr : r < 1) :
    Approx r (fun z => f z*g z) := by
  obtain ⟨T,hT⟩ := hg 1 one_pos
  obtain ⟨B,hB,hT'⟩ := poly_bound T hr
  intro ε hε
  obtain ⟨P,hP⟩ := hf (ε/2/(B+1)) (by positivity)
  obtain ⟨A,hA,hP'⟩ := poly_bound P hr
  obtain ⟨Q,hQ⟩ := hg (ε/2/A) (by positivity)
  refine ⟨P*Q,fun z hz => ?_⟩
  have H : ‖g z‖ ≤ B+1 := by
    linarith [norm_sub_norm_le (g z) (T.eval z),hT z hz,hT' z hz]
  rw [eval_mul,show f z*g z-P.eval z*Q.eval z =
    (f z-P.eval z)*g z+(g z-Q.eval z)*P.eval z by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_mul]
  have h₁ := (mul_le_mul_of_nonneg_left H (norm_nonneg (f z-P.eval z))).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < B+1)).mp (hP z hz))
  have h₂ := (mul_le_mul_of_nonneg_left (hP' z hz) (norm_nonneg (g z-Q.eval z))).trans_lt
    ((lt_div_iff₀ hA).mp (hQ z hz))
  linarith

theorem local_approx (hf : AnalyticAt F f 0) : ∃ t : ℝ, 0 < t ∧ Approx t f := by
  obtain ⟨P,R,h⟩ := hf
  obtain ⟨ρ,hρ,hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have H := h.tendstoUniformlyOn hR
  have hρ' : 0 < (ρ:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hρ)
  refine ⟨ρ/2,by positivity,?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp H ε hε).exists
  refine ⟨∑ i ∈ Finset.range n, C (P.coeff i)*X^i,fun z hz => ?_⟩
  have h₁ := hn z (by rw [Metric.mem_ball,dist_zero_right]; linarith)
  simp [dist_eq_norm,partialSum] at h₁
  simp [eval_finsetSum]
  simpa only [mul_comm (P.coeff _) (z^_)] using h₁

variable [IsUltrametricDist F] {p : ℕ}

theorem propagation (hF : ‖(p:F)‖ < 1) (hf : AnalyticAt F f 0)
    (step : ∀ R S : ℝ, R < 1 → (∀ z : F, ‖z‖ ≤ R → ‖sigma p z‖ ≤ S) →
      Approx S f → Approx R f) (hr : r < 1) : Approx r f := by
  obtain ⟨t,ht,ht'⟩ := local_approx hf
  let a := max ‖(p:F)‖ r
  have ha : 0 ≤ a := le_max_of_le_left (norm_nonneg _)
  have ha' : a < 1 := max_lt hF hr
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ht ha'
  have aux (k : ℕ) (R : ℝ) (hR : R ≤ r) (hk : a^k*R ≤ t) : Approx R f := by
    induction k generalizing R with
    | zero =>
      rw [pow_zero,one_mul] at hk
      intro ε hε
      obtain ⟨P,hP⟩ := ht' ε hε
      exact ⟨P,fun z hz => hP z (hz.trans hk)⟩
    | succ k ih =>
      by_cases h : R < 0
      · exact fun ε _ => ⟨0,fun z hz => False.elim ((norm_nonneg z).not_gt (hz.trans_lt h))⟩
      apply step R (a*R) (hR.trans_lt hr)
      · intro z hz
        exact (Continuation.powerContraction p r hr z (hz.trans hR)).trans
          (mul_le_mul_of_nonneg_left hz ha)
      · apply ih _ ((mul_le_of_le_one_left (le_of_not_gt h) ha'.le).trans hR)
        rwa [pow_succ,mul_assoc] at hk
  exact aux n r le_rfl ((mul_le_of_le_one_right (pow_nonneg ha _) hr.le).trans hn.le)

omit [IsUltrametricDist F] in
theorem Approx.subst {S : ℝ} (hf : Approx S f)
    (hs : ∀ z : F, ‖z‖ ≤ r → ‖sigma p z‖ ≤ S) :
    Approx r (fun z => f (sigma p z)) := by
  intro ε hε
  obtain ⟨P,hP⟩ := hf _ hε
  refine ⟨P.comp ((1+X)^p-1),fun z hz => ?_⟩
  simpa [eval_comp,sigma] using hP _ (hs z hz)

omit [IsUltrametricDist F] in
theorem Approx.eq (hf : Approx r f) (he : ∀ z : F, ‖z‖ ≤ r → g z = f z) : Approx r g := by
  intro ε hε
  obtain ⟨P,hP⟩ := hf _ hε
  exact ⟨P,fun z hz => by rw [he z hz]; exact hP _ hz⟩

variable [CharZero F] [CompleteSpace F]

theorem weight_approx (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (hr : r < 1) : Approx r (weight p : F → F) := by
  refine propagation hF (weight_analytic hp hF hnorm 0 (by simp)) ?_ hr
  intro R S hR hs h
  let P : Polynomial F := (∑ i ∈ Finset.range p, (1+X)^i)*C (p:F)⁻¹
  apply ((polynomial P).mul (h.subst hs) hR).eq
  intro z hz
  rw [weight_shift hp hF (hz.trans_lt hR)]
  simp [P,d,sigma,eval_finsetSum,div_eq_mul_inv]

theorem cleared (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (c : F → F) (hc : ∀ R : ℝ, R < 1 → Approx R c) (hf : AnalyticAt F f 0)
    (he : ∀ u, ‖u‖ < 1 → f u = weight p u*c u+f (sigma p u)/(p:F))
    (hr : r < 1) : Approx r f := by
  refine propagation hF hf ?_ hr
  intro R S hR hs h
  apply (((weight_approx hp hF hnorm hR).mul (hc R hR) hR).add
    ((h.subst hs).mul (polynomial (C (p:F)⁻¹)) hR)).eq
  intro z hz
  simpa only [eval_C,div_eq_mul_inv] using he z (hz.trans_lt hR)

omit [CharZero F] [IsUltrametricDist F] in
theorem integral_input (a : ℕ → F) (ha : ∀ i, ‖a i‖ ≤ 1) :
    AnalyticOnNhd F ((ofScalarsSum a : F → F)) {z | ‖z‖ < 1} ∧
    ∀ R : ℝ, R < 1 → Approx R ((ofScalarsSum a : F → F)) := by
  let P := ofScalars F a
  have H (r : ℝ) (hr : r < 1) : ∃ t : ℝ≥0, r < t ∧ (t:ℝ≥0∞) < P.radius := by
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hr zero_lt_one)
    obtain ⟨s,hs,hs'⟩ := exists_between ht'
    have ht0 := lt_of_le_of_lt (le_max_right r 0) ht
    let S : ℝ≥0 := ⟨s, (ht0.trans hs).le⟩
    refine ⟨⟨t,ht0.le⟩,(le_max_left _ _).trans_lt ht,lt_of_lt_of_le
      (ENNReal.coe_lt_coe.mpr (show (⟨t,ht0.le⟩:ℝ≥0) < S from hs)) ?_⟩
    apply le_radius_of_summable
    apply (summable_geometric_of_lt_one S.property hs').of_nonneg_of_le
      (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg S.property i))
    intro i
    rw [show P = ofScalars F a from rfl,ofScalars_norm]
    exact mul_le_of_le_one_left (pow_nonneg S.property _) (ha i)
  constructor
  · intro x hx
    obtain ⟨t,ht,ht'⟩ := H ‖x‖ hx
    apply P.analyticOnNhd
    rw [Metric.mem_eball,edist_zero_right]
    exact (ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < t from ht)).trans ht'
  · intro R hR ε hε
    obtain ⟨t,ht,ht'⟩ := H R hR
    have h := (P.hasFPowerSeriesOnBall (lt_of_le_of_lt bot_le ht')).tendstoUniformlyOn ht'
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h ε hε).exists
    refine ⟨∑ i ∈ Finset.range n, C (P.coeff i)*X^i,fun z hz => ?_⟩
    have h₁ := hn z (by rw [Metric.mem_ball,dist_zero_right]; exact hz.trans_lt ht)
    simp [dist_eq_norm,partialSum] at h₁
    simp [eval_finsetSum]
    rw [show (ofScalarsSum a : F → F) z = P.sum z from rfl]
    simpa only [mul_comm (P.coeff _) (z^_)] using h₁

theorem solution (hp : p.Prime) (hF : ‖(p:F)‖ < 1) (hnorm : ‖(p:F)‖ = (p:ℝ)⁻¹)
    (a : ℕ → F) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hj : deriv ((ofScalarsSum a : F → F)) 0 = ofScalarsSum a 0 / 2) :
    ∃ B : F → F, AnalyticOnNhd F B {z | ‖z‖ < 1} ∧
      (∀ R : ℝ, R < 1 → Approx R B) ∧
      ∀ z, ‖z‖ < 1 → B z = weight p z * (ofScalarsSum a : F → F) z + B (sigma p z)/(p:F) := by
  obtain ⟨hc,ha'⟩ := integral_input a ha
  obtain ⟨B,hB,he⟩ := global_cleared hp hF hnorm _ hc hj
  exact ⟨B,hB,fun _ hr => cleared hp hF hnorm _ ha' (hB 0 (by simp)) he hr,he⟩

end PaperProofs.ClosedDisk
