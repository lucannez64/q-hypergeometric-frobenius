import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace PaperProofs.Analytic

/-- Two exponents of the same nonzero phase in a block are separated by
at most its radial width. The reciprocal denominator bound is uniform. -/
theorem phaseEstimate (z : ℂ) (a b C δ : ℝ) (hz : ‖z‖ = 1)
    (hδ : |a-b| ≤ δ)
    (hden : ‖(1 - (b : ℂ) * z)⁻¹‖ ≤ C) :
    ‖(1 - (a : ℂ)*z)/(1 - (b : ℂ)*z)‖ ≤ 1 + C*δ := by
  have h' : ‖1 - (a : ℂ)*z‖ ≤ ‖1 - (b : ℂ)*z‖ + δ := by
    have t := norm_le_norm_sub_add (1 - (a : ℂ)*z) (1 - (b : ℂ)*z)
    rw [show 1 - (a : ℂ)*z - (1 - (b : ℂ)*z) = -(((a-b : ℝ) : ℂ)*z) by
      push_cast; ring, norm_neg, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at t
    linarith
  rw [div_eq_mul_inv, norm_mul]
  refine (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans ?_
  rw [add_mul, ← norm_mul]
  apply add_le_add
  · by_cases h0 : 1 - (b : ℂ)*z = 0
    · simp [h0]
    simp [h0]
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hden ((abs_nonneg _).trans hδ)

/-- A bound independent of both the number of blocks and the radial
parameter. Apply once per matched nonzero phase. -/
theorem phaseProduct (a : ℕ → ℂ) (C R : ℝ) (hc : 0 ≤ C)
    (hr : 0 ≤ R) (hr' : R ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ 1 + C * (R^i - R^(i+1))) (k : ℕ) :
    ‖∏ i ∈ Finset.range k, a i‖ ≤ Real.exp C := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (a i))
    (fun i _ => ha i)).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ (f := fun i : ℕ => C * (R^i - R^(i+1)))
    (fun i => mul_nonneg hc (sub_nonneg.mpr (pow_le_pow_of_le_one hr hr'
      (Nat.le_succ i))))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => R^i), pow_zero]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hc (sub_le_self _ (pow_nonneg hr _)))

/-- The removable zero-phase singularity, including unequal exponents. -/
theorem zeroPhase (a b : ℕ) (hb : b ≠ 0) :
    Tendsto (fun r : ℝ => (1-r^a)/(1-r^b)) (𝓝[<] 1) (𝓝 ((a:ℝ)/b)) := by
  have h (n : ℕ) : Tendsto (fun r : ℝ => ∑ i ∈ Finset.range n, r^i)
      (𝓝[<] 1) (𝓝 (n:ℝ)) := by
    have t : Continuous (fun r : ℝ => ∑ i ∈ Finset.range n, r^i) := by fun_prop
    simpa using t.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
  refine ((h a).div (h b) (by exact_mod_cast hb)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (ne_of_gt (show r < 1 from hr))
  rw [← geom_sum_mul_neg r a, ← geom_sum_mul_neg r b, mul_div_mul_right _ _ hn]
  rfl

/-- In the logarithmic column the zero-phase summand acquires an extra
power of the radial parameter. -/
theorem logPhase (a b : ℕ) (hb : b ≠ 0) :
    Tendsto (fun r : ℝ => (1-r^a)*r^b/(1-r^b)) (𝓝[<] 1) (𝓝 ((a:ℝ)/b)) := by
  have hr : Tendsto (fun r : ℝ => r^b) (𝓝[<] 1) (𝓝 1) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using ht.pow b
  simp_rw [mul_div_right_comm]
  simpa using (zeroPhase a b hb).mul hr

/-- Rigidity of the source parameter follows already from the linear
coefficient of the transformed classical logarithmic quotient. -/
theorem parameterRigidity {a b : ℚ} :
    1 - 2*a*(1-a) = 1 - 2*b*(1-b) ↔ a=b ∨ a=1-b := by
  constructor
  · intro h
    have he : (a-b)*(a-(1-b)) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp he
  · rintro (rfl|rfl) <;> ring

theorem linearMajorant (C ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    Summable (fun n : ℕ => C * (1 + n : ℝ) * ρ ^ n) := by
  have h : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ]
  have h' := (summable_geometric_of_norm_lt_one h).add
    (summable_pow_mul_geometric_of_norm_lt_one 1 h)
  simpa only [one_mul, pow_one, add_mul, mul_assoc] using h'.mul_left C

/-- A common geometric majorant allows the evaluation point to vary
arbitrarily on a closed disk. Only coefficient differences must converge. -/
theorem radialError {ι : Type*} {l : Filter ι} (a : ι → ℕ → ℂ) (b : ℕ → ℂ)
    (x : ι → ℂ) (C ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hx : ∀ i, ‖x i‖ ≤ ρ)
    (hlim : ∀ n, Tendsto (fun i => a i n) l (𝓝 (b n)))
    (hb : ∀ᶠ i in l, ∀ n, ‖a i n - b n‖ ≤ C * (1 + n : ℝ)) :
    Tendsto (fun i => ∑' n, (a i n - b n) * x i ^ n) l (𝓝 0) := by
  have ht : Tendsto (fun i => ∑' n, (a i n - b n) * x i ^ n) l
      (𝓝 (∑' _n : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (linearMajorant C ρ hρ hr) ?_ ?_
    · intro n
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hh := ((hlim n).sub_const (b n)).norm.mul_const (ρ ^ n)
      simp only [sub_self, norm_zero, zero_mul] at hh
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx i) n)
        (norm_nonneg _)
    · filter_upwards [hb] with i hi n
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hi n) (pow_le_pow_left₀ (norm_nonneg _) (hx i) n)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hi n))
  simpa using ht

theorem diskSummable {a : ℕ → ℂ} {x : ℂ} {ρ C : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hx : ‖x‖ ≤ ρ) (ha : ∀ n, ‖a n‖ ≤ C * (1+n : ℝ)) :
    Summable (fun n => a n * x ^ n) := by
  refine Summable.of_norm_bounded (linearMajorant C ρ hρ hr) (fun n => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg _) hx n)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (ha n))

/-- Local uniform convergence of the actual power series, with the
limit majorant derived from the approximants. -/
theorem uniformDisk {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ι → ℕ → ℂ) (b : ℕ → ℂ) (C ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hlim : ∀ n, Tendsto (fun i => a i n) l (𝓝 (b n)))
    (ha : ∀ᶠ i in l, ∀ n, ‖a i n‖ ≤ C * (1 + n : ℝ)) :
    TendstoUniformlyOn (fun i x => ∑' n, a i n * x ^ n)
      (fun x => ∑' n, b n * x ^ n) l {x : ℂ | ‖x‖ ≤ ρ} := by
  have hb (n : ℕ) : ‖b n‖ ≤ C * (1 + n : ℝ) :=
    le_of_tendsto (hlim n).norm (ha.mono fun _ hi => hi n)
  let S := {x : ℂ | ‖x‖ ≤ ρ}
  let L : Filter (ι × S) := l ×ˢ Filter.principal Set.univ
  have hf : Tendsto Prod.fst L l := tendsto_fst
  have ht := radialError (l := L) (fun y n => a y.1 n) b (fun y => y.2.val)
    (2*C) ρ hρ hr (fun y => y.2.property) (fun n => (hlim n).comp hf) (by
      filter_upwards [hf.eventually ha] with y hy n
      exact (norm_sub_le _ _).trans ((add_le_add (hy n) (hb n)).trans (by linarith)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he := (Metric.tendsto_nhds.mp ht ε hε)
  change ∀ᶠ y in l ×ˢ Filter.principal (Set.univ : Set S), _ at he
  rw [eventually_prod_principal_iff] at he
  filter_upwards [ha, he] with i hi h x hx
  specialize h (⟨x,hx⟩ : S) (Set.mem_univ _)
  simp only [sub_mul, (diskSummable hρ hr hx hi).tsum_sub
    (diskSummable hρ hr hx hb), dist_zero_right] at h
  rw [dist_comm, dist_eq_norm]
  exact h

variable {K : Type*} [NormedField K]

/-- In the Banach algebra of a closed disk use e(v) = v² E(v). This
form of the series is defined even at v=0 and does not divide by v. -/
theorem normalShear {A : Type*} [NormedCommRing A] [CompleteSpace A]
    (u E : ℕ → A) (r C : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hu : ∀ n, ‖u n‖ ≤ ‖u 0‖ * r^n) (he : ∀ n, ‖E n‖ ≤ C) :
    Summable (fun n => ‖u 0 * u n * E n‖) ∧
    Summable (fun n => u 0 * u n * E n) := by
  have h := (summable_geometric_of_lt_one hr hr').mul_left (‖u 0‖^2 * C)
  have t : Summable (fun n => ‖u 0 * u n * E n‖) := by
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    calc
      _ ≤ ‖u 0 * u n‖ * ‖E n‖ := norm_mul_le _ _
      _ ≤ (‖u 0‖ * (‖u 0‖ * r^n)) * C :=
        mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))) (he n)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact ⟨t,t.of_norm⟩

/-- After removing the linear jet, the shear terms are summable. -/
theorem shearSeries [CompleteSpace K] (u : ℕ → K) (e : K → K) (r C : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 ≤ C)
    (hu : ∀ n, ‖u n‖ ≤ ‖u 0‖ * r^n)
    (he : ∀ n, ‖e (u n)‖ ≤ C * ‖u n‖ ^ 2) :
    Summable (fun n => u 0 / u n * e (u n)) := by
  have h := (summable_geometric_of_lt_one hr hr').mul_left (C * ‖u 0‖ ^ 2)
  refine Summable.of_norm_bounded h (fun n => ?_)
  by_cases hn : u n = 0
  · simp only [hn, div_zero, zero_mul, norm_zero]
    positivity
  rw [norm_mul, norm_div]
  calc
    _ ≤ ‖u 0‖ / ‖u n‖ * (C * ‖u n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (he n) (by positivity)
    _ = C * ‖u 0‖ * ‖u n‖ := by field_simp [norm_ne_zero_iff.mpr hn]
    _ ≤ C * ‖u 0‖ * (‖u 0‖ * r^n) :=
      mul_le_mul_of_nonneg_left (hu n) (by positivity)
    _ = _ := by ring

/-- The analytic sum solves the Frobenius equation by removing its first term.
Here u n is q^(p^n)-1 and d = [p]_q. -/
theorem shearEquation (u : ℕ → K) (e : K → K) (γ d : K)
    (h0 : u 0 ≠ 0) (hd : d ≠ 0) (h1 : u 1 = u 0 * d)
    (hs : Summable (fun n => u 0 / u n * e (u n))) :
    (-γ + ∑' n, u 0 / u n * e (u n)) -
      (-γ + ∑' n, u 1 / u (n+1) * e (u (n+1))) / d =
      e (u 0) - γ * (1 - 1/d) := by
  have shift : (fun n : ℕ => u 1 / u (n+1) * e (u (n+1))) =
      (fun n => d * (u 0 / u (n+1) * e (u (n+1)))) := by
    funext n
    conv_lhs => lhs; lhs; rw [h1]
    ring
  rw [shift, tsum_mul_left, hs.tsum_eq_zero_add, div_self h0, one_mul]
  field_simp
  ring

/-- Local continuation at any finite depth, valid in a field of meromorphic
germs.  The identity clears the entire product of the linear factors. -/
theorem clearedIterate (u h c : ℕ → K)
    (step : ∀ i, u (i+1) * h i = u (i+1) * c i + u i * h (i+1))
    (hu : ∀ i, u i ≠ 0) (k : ℕ) :
    u k * h 0 = u 0 * h k + u 0 * u k * ∑ i ∈ Finset.range k, c i / u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    apply mul_left_cancel₀ (hu k)
    rw [show u k * (u (k+1) * h 0) = u (k+1) * (u k * h 0) by ring, ih]
    rw [show u (k+1) * (u 0 * h k + u 0 * u k * ∑ i ∈ Finset.range k, c i / u i) =
      u 0 * (u (k+1) * h k) + u (k+1) * (u 0 * u k * ∑ i ∈ Finset.range k, c i / u i)
      by ring, step]
    field_simp [hu k]
    ring

end PaperProofs.Analytic

namespace PaperProofs.Continuation
variable {K : Type*} [NontriviallyNormedField K]

noncomputable def liftStep (σ g H : K → K) (p : K) : ℕ → K → K
  | 0 => H
  | n+1 => fun x => g x + liftStep σ g H p n (σ x) / p

/-- Continue the cleared entry H=w*h by H=g+H∘σ/p, with g=w*c.
Only the initial disk needs a solution. No division by a cyclotomic
factor occurs, even at points mapping directly to the center. -/
theorem extendCleared (σ g H : K → K) (p : K) (U V : Set K)
    (ho : IsOpen U) (hv : IsOpen V) (hs : Set.MapsTo σ U U)
    (ht : Set.MapsTo σ V V) (ha : AnalyticOnNhd K σ U)
    (hg : AnalyticOnNhd K g U) (hh : AnalyticOnNhd K H V)
    (he : ∀ x ∈ V, H x = g x + H (σ x) / p)
    (reach : ∀ x ∈ U, ∃ n : ℕ, σ^[n] x ∈ V) :
    ∃ B : K → K, AnalyticOnNhd K B U ∧ Set.EqOn B H (U ∩ V) ∧
      ∀ x ∈ U, B x = g x + B (σ x) / p := by
  let F := liftStep σ g H p
  have localEq (x : K) (hx : x ∈ V) (k : ℕ) : F k x = H x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      change g x + F k (σ x) / p = H x
      rw [ih _ (ht hx), ← he x hx]
  have stable (n : ℕ) (x : K) (hx : σ^[n] x ∈ V) (k : ℕ) :
      F (n+k) x = F n x := by
    induction n generalizing x with
    | zero =>
      rw [Nat.zero_add]
      exact localEq x hx k
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hx
      rw [Nat.succ_add]
      change g x + F (n+k) (σ x) / p = g x + F n (σ x) / p
      rw [ih _ hx]
  classical
  let B := fun x => if h : x ∈ U then F (reach x h).choose x else H x
  have agree (x : K) (hx : x ∈ U) (n : ℕ) (hn : σ^[n] x ∈ V) : B x = F n x := by
    simp only [B, dite_eq_left hx]
    rw [← stable _ x (reach x hx).choose_spec n, Nat.add_comm,
      stable n x hn]
  refine ⟨B, ?_, fun x hx => agree x hx.1 0 hx.2, ?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := reach x hx
    induction n generalizing x with
    | zero =>
      apply (hh x hn).congr
      filter_upwards [ho.mem_nhds hx, hv.mem_nhds (show x ∈ V from hn)] with y hy hy'
      exact (agree y hy 0 hy').symm
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      have hnext := ih (σ x) (hs hx) hn
      apply ((hg x hx).add ((hnext.comp (ha x hx)).div_const (c := p))).congr
      filter_upwards [ho.mem_nhds hx] with y hy
      obtain ⟨k,hk⟩ := reach (σ y) (hs hy)
      change g y + B (σ y) / p = B y
      rw [agree _ (hs hy) k hk, agree y hy (k+1) (by rwa [Function.iterate_succ_apply])]
      rfl
  · intro x hx
    obtain ⟨k,hk⟩ := reach (σ x) (hs hx)
    rw [agree _ (hs hx) k hk, agree x hx (k+1) (by rwa [Function.iterate_succ_apply])]
    rfl

theorem uniqueCleared (σ g B C : K → K) (p : K) (U V : Set K)
    (hs : Set.MapsTo σ U U) (init : Set.EqOn B C (U ∩ V))
    (hb : ∀ x ∈ U, B x = g x + B (σ x) / p)
    (hc : ∀ x ∈ U, C x = g x + C (σ x) / p)
    (reach : ∀ x ∈ U, ∃ n : ℕ, σ^[n] x ∈ V) : Set.EqOn B C U := by
  intro x hx
  obtain ⟨n,hn⟩ := reach x hx
  induction n generalizing x with
  | zero => exact init ⟨hx,hn⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    rw [hb x hx, hc x hx, ih (hs hx) hn]

/-- Quantitative entrance to the initial disk from any fixed smaller
closed disk, given the binomial contraction estimate on that disk. -/
theorem enterDisk (σ : K → K) (R r t : ℝ) (hr : 0 < r)
    (ht : 0 ≤ t) (ht' : t < 1)
    (step : ∀ z, ‖z‖ ≤ R → ‖σ z‖ ≤ t * ‖z‖) :
    ∃ n : ℕ, ∀ z, ‖z‖ ≤ R → ‖σ^[n] z‖ < r := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht').mul_const R
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hr)).exists
  refine ⟨n,fun z hz => lt_of_le_of_lt ?_ hn⟩
  clear hn
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (step _ (ih.trans (mul_le_of_le_one_left ((norm_nonneg z).trans hz)
      (pow_le_one₀ ht ht'.le)))).trans (mul_le_mul_of_nonneg_left ih ht)

theorem powerContraction [IsUltrametricDist K] (p : ℕ) (R : ℝ) (hr : R < 1)
    (z : K) (hz : ‖z‖ ≤ R) :
    ‖(1+z)^p-1‖ ≤ max ‖(p : K)‖ R * ‖z‖ := by
  have h0 := (norm_nonneg _).trans hz
  have hq : ‖1+z‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (hz.trans hr.le))
  have hp (i : ℕ) : ‖(1+z)^i-1‖ ≤ R := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [pow_succ, show (1+z)^i*(1+z)-1 = ((1+z)^i-1)*(1+z)+z by ring]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_mul]
      exact max_le ((mul_le_of_le_one_right (norm_nonneg _) hq).trans ih) hz
  have hs (i : ℕ) : ‖(∑ j ∈ Finset.range i, (1+z)^j) - (i:K)‖ ≤ R := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (hp i))
  rw [← geom_sum_mul, add_sub_cancel_left, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ha := IsUltrametricDist.norm_add_le_max (p:K)
    ((∑ j ∈ Finset.range p, (1+z)^j) - (p:K))
  rw [add_sub_cancel] at ha
  exact ha.trans (max_le_max le_rfl (hs p))

theorem powerEnters [IsUltrametricDist K] (p : ℕ) (R r : ℝ)
    (hp : ‖(p:K)‖ < 1) (hr : R < 1) (hr' : 0 < r) :
    ∃ n : ℕ, ∀ z : K, ‖z‖ ≤ R → ‖(1+z)^(p^n)-1‖ < r := by
  let σ : K → K := fun z => (1+z)^p-1
  obtain ⟨n,hn⟩ := enterDisk σ R r _ hr' (le_max_of_le_left (norm_nonneg _))
    (max_lt hp hr) (powerContraction p R hr)
  refine ⟨n,fun z hz => ?_⟩
  have h (k : ℕ) : σ^[k] z = (1+z)^(p^k)-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
      simp [σ]
  rw [← h]
  exact hn z hz

end PaperProofs.Continuation
