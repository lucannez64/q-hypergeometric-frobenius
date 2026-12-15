import PaperProofs.TateLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.PowerSeries.PiTopology

noncomputable section
namespace PaperProofs.LogLimit
open IsUltrametricDist Filter Topology PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
variable {L : Type*} [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L]

theorem powers {y : PowerSeries L} (hy : ‖constantCoeff y‖ < 1) :
    Tendsto (fun n : ℕ => y^n) atTop (𝓝 0) := by
  apply (tendsto_iff_coeff_tendsto _ _ _ _).mpr
  intro i
  simp only [map_zero]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      simpa only [coeff_zero_eq_constantCoeff,map_pow] using
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy
    | succ k =>
      have h : Tendsto (fun n : ℕ => coeff k (y^n * derivative y)) atTop (𝓝 0) := by
        simp only [coeff_mul]
        have hz : (0:L) = ∑ _a ∈ Finset.antidiagonal k, (0:L) := by simp
        rw [hz]
        apply tendsto_finsetSum
        intro a ha
        have ha' := Finset.mem_antidiagonal.mp ha
        simpa using (ih a.1 (by omega)).mul_const (coeff a.2 (derivative y))
      rw [← tendsto_add_atTop_iff_nat 1]
      have h' : Tendsto (fun n : ℕ => coeff k (derivative (y^(n+1)))) atTop (𝓝 0) := by
        simp only [derivative_pow,Nat.add_sub_cancel,mul_assoc,← map_natCast (C (R:=L)),coeff_C_mul]
        have hn := h.norm
        rw [norm_zero] at hn
        apply squeeze_zero_norm' _ hn
        filter_upwards with n
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)
      simp only [coeff_derivative] at h'
      simpa [mul_div_cancel_right₀,show (k:L)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k] using
        h'.div_const ((k:L)+1)

def trunc (y : PowerSeries L) (n : ℕ) :=
  ∑ j ∈ Finset.range n, -C ((↑j+1 : L)⁻¹) * y^(j+1)

omit [IsUltrametricDist L] in
theorem identity (y : PowerSeries L) (n : ℕ) :
    derivative (trunc y n) * (1-y) = (1-y^n) * derivative (1-y) := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    have e : derivative (-C ((↑n+1 : L)⁻¹) * y^(n+1)) = -(y^n * derivative y) := by
      have h : (n:L)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,map_neg,derivative_C,neg_zero,mul_zero,zero_add,derivative_pow,
        Nat.add_sub_cancel,← mul_assoc,← mul_assoc,neg_mul,← map_natCast (C (R:=L)),
        Nat.cast_succ,← map_mul,inv_mul_cancel₀ h,map_one]
      ring
    rw [trunc,Finset.sum_range_succ,map_add,add_mul,e,← trunc,ih,map_sub,derivative_one,pow_succ]
    ring

theorem limit {y : PowerSeries L} (hy : ‖constantCoeff y‖ < 1)
    (g : PowerSeries L) (hd : derivative g * (1-y) = derivative (1-y))
    (hc : Tendsto (fun n => constantCoeff (trunc y n)) atTop (𝓝 (constantCoeff g))) :
    Tendsto (trunc y) atTop (𝓝 g) := by
  have hn : constantCoeff (1-y) ≠ 0 := by
    rw [map_sub,map_one,sub_ne_zero]
    intro h
    rw [← h,norm_one] at hy
    exact lt_irrefl _ hy
  have H := ((tendsto_const_nhds (x := (1:PowerSeries L))).sub (powers hy)).mul_const
    (derivative (1-y) * (1-y)⁻¹)
  have he (n : ℕ) : (1-y^n) * (derivative (1-y) * (1-y)⁻¹) = derivative (trunc y n) := by
    rw [← mul_assoc,← identity,mul_assoc,PowerSeries.mul_inv_cancel _ hn,mul_one]
  simp only [he,sub_zero,one_mul] at H
  rw [show derivative (1-y) * (1-y)⁻¹ = derivative g by
    rw [← hd,mul_assoc,PowerSeries.mul_inv_cancel _ hn,mul_one]] at H
  apply (tendsto_iff_coeff_tendsto _ _ _ _).mpr
  rintro (_|k)
  · simpa only [coeff_zero_eq_constantCoeff] using hc
  have hk := (tendsto_iff_coeff_tendsto _ _ _ _).mp H k
  simp only [coeff_derivative] at hk
  simpa [mul_div_cancel_right₀,show (k:L)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k] using
    hk.div_const ((k:L)+1)

open TateLog
theorem tate [Algebra ℚ L] (J : PowerSeries L) (hJ : constantCoeff J = 0)
    (p : ℕ) (hp : p ≠ 0) (w : ℕ) (a c : L) (ha : ‖1-a‖ < 1)
    (hc : Tendsto (fun n => ∑ j ∈ Finset.range n, -((↑j+1:L)⁻¹) * (1-a)^(j+1))
      atTop (𝓝 c)) :
    Tendsto (trunc (1-C a * ratio p hp (subst J (exp L) ^ w))) atTop
      (𝓝 (C c + (w:PowerSeries L) * ((p:PowerSeries L)*J - expand p hp J))) := by
  let f := ratio p hp (subst J (exp L) ^ w)
  have he : constantCoeff (subst J (exp L)) = 1 := by
    rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hJ,constantCoeff_exp,map_one]
  have hf : constantCoeff f = 1 := by simp [f,ratio,constantCoeff_expand,he]
  rw [← normalized_unit J hJ p hp w]
  change Tendsto (trunc (1-C a * f)) atTop (𝓝 (C c + logOf f))
  apply limit
  · simpa [hf] using ha
  · rw [sub_sub_cancel,map_add,derivative_C,zero_add,Derivation.leibniz,
      derivative_C,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_left_comm,derivative_formula hf]
  · simpa [trunc,hf,constantCoeff_logOf hf] using hc

end PaperProofs.LogLimit
