import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import PaperProofs.TateComparison

noncomputable section
namespace PaperProofs.TateLog
open PowerSeries
variable {L : Type*} [Field L] [Algebra ℚ L] {f g : PowerSeries L}

theorem derivative_formula (hf : constantCoeff f = 1) :
    derivative (logOf f) * f = derivative f := by
  have H : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have E := congrArg (substAlgHom (R:=L) H) (derivative_log_mul_one_add_X (A:=L))
  rw [map_mul,map_add,map_one,substAlgHom_X,add_sub_cancel] at E
  rw [logOf_eq,derivative_subst H,map_sub,derivative_one,sub_zero,mul_right_comm,
    ← coe_substAlgHom H,E,one_mul]

theorem product (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f*g) = logOf f + logOf g := by
  let _ : HasUniqueDiv L := .of_module_rat L
  have he : constantCoeff (f*g) = 1 := by rw [map_mul,hf,hg,one_mul]
  apply derivative.ext
  · apply (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (f*g)) by simp [he])).mul_left_inj.mp
    rw [derivative_formula he,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination -g * derivative_formula hf - f * derivative_formula hg
  · rw [constantCoeff_logOf he,map_add,constantCoeff_logOf hf,constantCoeff_logOf hg,add_zero]

theorem power (hf : constantCoeff f = 1) (p : ℕ) :
    logOf (f^p) = p * logOf f := by
  induction p with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    let _ : HasUniqueDiv L := .of_module_rat L
    apply derivative.ext
    · simpa using derivative_formula (L:=L) (f:=1) (by simp)
    · rw [constantCoeff_logOf (by simp),map_zero]
  | succ p ih =>
    rw [pow_succ,product (by simp [hf]) hf,ih,Nat.cast_succ,add_mul,one_mul]

theorem exp_log (hg : constantCoeff g = 0) :
    logOf (subst g (exp L)) = g := by
  have hs := HasSubst.of_constantCoeff_zero' hg
  have E := subst_comp_subst_apply (HasSubst.exp_sub_one (A:=L)) hs (log L)
  have ho : subst g (1 : PowerSeries L) = 1 := by rw [← coe_substAlgHom hs,map_one]
  rw [subst_log_exp_sub_one,subst_X hs,subst_sub hs,ho] at E
  exact E.symm

theorem expand_log (hf : constantCoeff f = 1) (p : ℕ) (hp : p ≠ 0) :
    logOf (expand p hp f) = expand p hp (logOf f) := by
  have hs : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hx : HasSubst (X^p : PowerSeries L) :=
    HasSubst.of_constantCoeff_zero' (by simp [hp])
  rw [logOf_eq,logOf_eq,expand_apply _ _ (subst _ _),subst_comp_subst_apply hs hx,← expand_apply,map_sub,map_one]

def ratio (p : ℕ) (hp : p ≠ 0) (f : PowerSeries L) := f^p * (expand p hp f)⁻¹

theorem ratio_log (p : ℕ) (hp : p ≠ 0) (hf : constantCoeff f = 1) :
    logOf (ratio p hp f) = p * logOf f - expand p hp (logOf f) := by
  have he : constantCoeff (expand p hp f) = 1 := by rw [constantCoeff_expand,hf]
  have hr : constantCoeff (ratio p hp f) = 1 := by simp [ratio,hf,he]
  have H := product hr he
  rw [show ratio p hp f * expand p hp f = f^p by
    rw [ratio,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [he]),mul_one],
    power hf,expand_log hf] at H
  exact eq_sub_of_add_eq H.symm

theorem normalized_unit (J : PowerSeries L) (hJ : constantCoeff J = 0)
    (p : ℕ) (hp : p ≠ 0) (w : ℕ) :
    logOf (ratio p hp (subst J (exp L) ^ w)) =
      (w:PowerSeries L) * (p*J - expand p hp J) := by
  have h : constantCoeff (subst J (exp L)) = 1 := by
    rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hJ,constantCoeff_exp,map_one]
  rw [ratio_log p hp (by simp [h]),power h,exp_log hJ,map_mul,map_natCast]
  ring

theorem comparison (J : PowerSeries L) (hJ : constantCoeff J = 0)
    (p : ℕ) (hp : p ≠ 0) (w : ℕ) (c : PowerSeries L) :
    let l := (w:PowerSeries L) * (p*c) + logOf (ratio p hp (subst J (exp L) ^ w))
    let B : M (PowerSeries L) := !![-w,0;0,1]
    let φ : M (PowerSeries L) := !![1,-l;0,p]
    φ * B = B * (U J * K (p:PowerSeries L) c * U (-expand p hp J)) := by
  intro l B φ
  have H : l = (w:PowerSeries L) * (p*c + p*J - expand p hp J) := by
    dsimp only [l]
    rw [normalized_unit J hJ p hp w]
    ring
  exact (Tate.tate_basis (p:PowerSeries L) w l c J (expand p hp J) 0 H).1

end PaperProofs.TateLog
