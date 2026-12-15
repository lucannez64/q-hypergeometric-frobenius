import PaperProofs.CommutingShears
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Rat.Lemmas

namespace PaperProofs
open Matrix
variable {F : Type*} [Field F]

theorem unipotent_centralizer (T : M F) (ht : T.det≠0) {q : F} (hq : q≠1)
    (e : T * U (q-1)=U (q-1)*T) : ∃ a h : F, a ≠ 0 ∧ T=a • U h := by
  have a := congrArg (fun S : M F => S 0 0) e
  have b := congrArg (fun S : M F => S 0 1) e
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at a b
  simp [U] at a b
  have z : T 1 0=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq)
    grind
  have w : T 1 1=T 0 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq)
    grind
  have h : T 0 0 ≠ 0 := by intro hh; simp [det_fin_two,z,hh] at ht
  refine ⟨_, T 0 1/T 0 0,h,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U,z,w,h]
  field_simp

theorem cusp_obstruction {z a g h c : F} {p : ℕ} (hz : IsPrimitiveRoot z p)
    (hp : 1<p) (ha : a≠0)
    (e : K (qnum p z) c * (a • U (-g)) = (a • U h) * diag (qnum p z)) :
    g=0 := by
  rw [qnum_zero hz hp] at e
  have t := congrArg (fun S : M F => S 0 1) e
  simp [K,diag,U,ha,Matrix.mul_apply,Fin.sum_univ_two] at t
  exact t

def frame (h w : F) : M F := !![1,h*w;0,w]

theorem clearing {d c h h' w w' p : F} (hd : d≠0)
    (hw : d*w'=p*w) (hh : h-h'/d=c) :
    K d c * frame h' w'= frame h w * diag p ∧ (frame h w).det=w := by
  have e : d*h-h'=c*d := by field_simp at hh; grind
  refine ⟨?_,by simp [frame,det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K,diag,frame] <;> grind

/-- Cleared numerator [p^k]_q h(q) after k substitutions.
The only remaining h is evaluated at the end of the orbit. -/
def numerator (p : ℕ) (c h : F → F) : ℕ → F → F
  | 0,q => h q
  | k+1,q => qnum (p^(k+1)) q*c q + numerator p c h k (q^p)

theorem iterate_cleared (p : ℕ) (c h : F → F) (k : ℕ) (q : F)
    (e : ∀ i<k, let y := q^(p^i); qnum p y * h y = qnum p y*c y + h (y^p)) :
    numerator p c h k q = qnum (p^k) q * h q := by
  induction k generalizing q with
  | zero => simp [numerator,qnum]
  | succ k ih =>
    have a := e 0 (Nat.zero_lt_succ k)
    simp only [pow_zero,pow_one] at a
    have H := ih (q^p) (fun i hi => by
      simpa only [← pow_mul,← pow_succ'] using e (i+1) (by omega))
    rw [numerator,H,pow_succ',← qnum_mul]
    linear_combination -qnum (p^k) (q^p)*a

theorem residue {p : ℕ} (hp : 1<p) (c h : F → F) (g : F) (h0 : h 1 = -g)
    (k : ℕ) {z : F} (hz : IsPrimitiveRoot z (p^k)) :
    (z-1)*numerator p c h k z = -(z-1)*g := by
  have H (j : ℕ) (y : F) (hy : IsPrimitiveRoot y (p^j)) :
      numerator p c h j y = -g := by
    induction j generalizing y with
    | zero =>
      have t := hy.pow_eq_one
      simp only [pow_zero,pow_one] at t
      simp [numerator,t,h0]
    | succ j ih =>
      have hr := hy.pow_of_dvd (show p≠0 by omega) (by rw [pow_succ]; exact dvd_mul_left _ _)
      rw [pow_succ,Nat.mul_div_cancel _ (by omega : 0<p)] at hr
      rw [numerator,qnum_zero hy (one_lt_pow₀ hp (Nat.succ_ne_zero j)),ih _ hr]
      ring
  rw [H k z hz]
  ring

theorem boundary [CharZero F] {p : ℕ} (hp : 1<p) (c : F → F) (g : F)
    (B : F → M F) (h0 : B 1=U (-g))
    (e : ∀ q, K (qnum p q) (c q) * B (q^p) = B q * diag (p:F))
    (k : ℕ) {z : F} (hz : IsPrimitiveRoot z (p^(k+1))) :
    B z = !![1,-g/(p:F)^(k+1);0,0] := by
  have hn : (p:F)≠0 := Nat.cast_ne_zero.mpr (by omega)
  induction k generalizing z with
  | zero =>
    rw [pow_one] at hz
    have h := e z
    rw [hz.pow_eq_one,h0,qnum_zero hz hp] at h
    ext i j
    have t := congrArg (fun S : M F => S i j) h
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] at t <;>
      simp [K,U,diag,hn] at t ⊢ <;> (try field_simp) <;> grind
  | succ k ih =>
    have hr := hz.pow_of_dvd (show p≠0 by omega) (by rw [pow_succ]; exact dvd_mul_left _ _)
    rw [pow_succ,Nat.mul_div_cancel _ (by omega : 0<p)] at hr
    have h := e z
    rw [ih hr] at h
    ext i j
    have t := congrArg (fun S : M F => S i j) h
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] at t <;>
      simp [K,diag,hn] at t ⊢ <;> (try rw [pow_succ]) <;> (try field_simp at t ⊢) <;> grind

theorem kernel_line (g d : F) (hd : d≠0) (v : Fin 2 → F) :
    (!![1,-g/d;0,0] : M F) *ᵥ v = 0 ↔
      ∃ a : F, v = diag d *ᵥ (a • ![g,1]) := by
  constructor
  · intro h
    have e := congrFun h 0
    simp [mulVec,dotProduct,Fin.sum_univ_two] at e
    refine ⟨v 1/d,?_⟩
    ext i
    fin_cases i <;> simp [diag,mulVec,dotProduct,Fin.sum_univ_two,hd] <;>
      field_simp at e ⊢ <;> grind
  · rintro ⟨a,rfl⟩
    ext i
    fin_cases i <;> simp [diag,mulVec,dotProduct,Fin.sum_univ_two] <;> field_simp <;> ring

open Polynomial in
theorem centralizer (A B : M ℚ)
    (ha : A.charpoly=X^2+3*X+3) (hb : B.charpoly=X^2+2*X+5) : A*B≠B*A := by
  intro hc
  rw [charpoly_fin_two] at ha hb
  have a := congrArg (fun f : ℚ[X] => f.eval 0) ha
  have b := congrArg (fun f : ℚ[X] => f.eval 0) hb
  have c := congrArg (fun f : ℚ[X] => f.eval 1) ha
  have d := congrArg (fun f : ℚ[X] => f.eval 1) hb
  simp [det_fin_two,trace_fin_two] at a b c d
  have e := congrArg (fun S : M ℚ => S 0 0) hc
  have f := congrArg (fun S : M ℚ => S 0 1) hc
  simp [Matrix.mul_apply,Fin.sum_univ_two] at e f
  have da : (A 0 0-A 1 1)^2+4*A 0 1*A 1 0 = -3 := by
    have ta : A 0 0+A 1 1 = -3 := by linear_combination a-c
    linear_combination (A 0 0+A 1 1-3)*ta - 4*a
  have db : (B 0 0-B 1 1)^2+4*B 0 1*B 1 0 = -16 := by
    have tb : B 0 0+B 1 1 = -2 := by linear_combination b-d
    linear_combination (B 0 0+B 1 1-2)*tb - 4*b
  have hn : A 0 1 ≠ 0 := by intro hz; rw [hz] at da; nlinarith [sq_nonneg (A 0 0-A 1 1)]
  have hs : IsSquare (16/3 : ℚ) := by
    refine ⟨B 0 1/A 0 1,?_⟩
    field_simp
    linear_combination (A 0 1)^2*db - (B 0 1)^2*da +
      (B 0 1*(A 0 0-A 1 1)+A 0 1*(B 0 0-B 1 1))*f - 4*A 0 1*B 0 1*e
  have h := (Rat.isSquare_iff.mp hs).2
  rw [show (16/3 : ℚ).den = 3 by decide +kernel] at h
  obtain ⟨j,hj⟩ := h
  by_cases hj' : j ≤ 1 <;> nlinarith

open Polynomial in
theorem centralizer_legendre (A B : M ℚ)
    (ha : A.charpoly=X^2+3) (hb : B.charpoly=X^2+2*X+5) : A*B≠B*A := by
  intro hc
  rw [charpoly_fin_two] at ha hb
  have a := congrArg (fun f : ℚ[X] => f.eval 0) ha
  have b := congrArg (fun f : ℚ[X] => f.eval 0) hb
  have c := congrArg (fun f : ℚ[X] => f.eval 1) ha
  have d := congrArg (fun f : ℚ[X] => f.eval 1) hb
  simp [det_fin_two,trace_fin_two] at a b c d
  have e := congrArg (fun S : M ℚ => S 0 0) hc
  have f := congrArg (fun S : M ℚ => S 0 1) hc
  simp [Matrix.mul_apply,Fin.sum_univ_two] at e f
  have da : (A 0 0-A 1 1)^2+4*A 0 1*A 1 0 = -12 := by
    have ta : A 0 0+A 1 1 = 0 := by linear_combination a-c
    linear_combination (A 0 0+A 1 1)*ta - 4*a
  have db : (B 0 0-B 1 1)^2+4*B 0 1*B 1 0 = -16 := by
    have tb : B 0 0+B 1 1 = -2 := by linear_combination b-d
    linear_combination (B 0 0+B 1 1-2)*tb - 4*b
  have hn : A 0 1 ≠ 0 := by intro hz; rw [hz] at da; nlinarith [sq_nonneg (A 0 0-A 1 1)]
  have hs : IsSquare (4/3 : ℚ) := by
    refine ⟨B 0 1/A 0 1,?_⟩
    field_simp
    linear_combination ((A 0 1)^2*db - (B 0 1)^2*da +
      (B 0 1*(A 0 0-A 1 1)+A 0 1*(B 0 0-B 1 1))*f - 4*A 0 1*B 0 1*e) / 4
  have h := (Rat.isSquare_iff.mp hs).2
  rw [show (4/3 : ℚ).den = 3 by decide +kernel] at h
  obtain ⟨j,hj⟩ := h
  by_cases hj' : j ≤ 1 <;> nlinarith


theorem diag_pow (d : F) (k : ℕ) : (diag d)^k=diag (d^k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [diag,one_apply]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag]

theorem inverse_transport [CharZero F] {p : ℕ} (hp : 1<p) (c : F → F) (g : F)
    (B : F → M F) (h0 : B 1=U (-g))
    (e : ∀ q, K (qnum p q) (c q) * B (q^p) = B q * diag (p:F))
    (k : ℕ) {z : F} (hz : IsPrimitiveRoot z (p^(k+1))) (v : Fin 2 → F) :
    B z *ᵥ v = 0 ↔
      ∃ a : F, (diag (p:F)⁻¹)^(k+1) *ᵥ v = a • ![g,1] := by
  have hn : (p:F)≠0 := Nat.cast_ne_zero.mpr (by omega)
  rw [boundary hp c g B h0 e k hz,kernel_line _ _ (pow_ne_zero _ hn),diag_pow,inv_pow]
  have cancel (t : F) (h : t≠0) : diag t⁻¹ * diag t=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag,h,one_apply]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,by rw [mulVec_mulVec,cancel _ (pow_ne_zero _ hn),one_mulVec]⟩
  · rintro ⟨a,ha⟩
    have hc := cancel ((p:F)^(k+1))⁻¹ (inv_ne_zero (pow_ne_zero _ hn))
    rw [inv_inv] at hc
    exact ⟨a,by rw [← ha,mulVec_mulVec,hc,one_mulVec]⟩


/-- Two point obstruction. The Frobenius law alone suffices at 1 and z. -/
theorem two_point [CharZero F] {p : ℕ} (hp : 1<p) {z : F}
    (hz : IsPrimitiveRoot z p) (g c : F) (T : F → M F) (ht : (T 1).det ≠ 0)
    (e1 : K (p:F) (-(1-1/(p:F))*g) * T 1 = T 1 * diag (p:F))
    (ez : K (qnum p z) c * T (z^p) = T z * diag (qnum p z)) : g=0 := by
  rw [qnum_zero hz hp,hz.pow_eq_one] at ez
  have a := congrArg (fun S : M F => S 0 1) ez
  have b := congrArg (fun S : M F => S 0 1) e1
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at a b
  simp [K,diag] at a b
  have d : T 1 1 1 ≠ 0 := by intro h; simp [det_fin_two,a,h] at ht
  have hn : (p:F)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (p:F)≠1 := by exact_mod_cast (show p≠1 by omega)
  have hu : 1-1/(p:F)≠0 :=
    sub_ne_zero.mpr (fun bad => he (by simpa using (div_eq_iff hn).mp bad.symm |>.symm))
  grind

end PaperProofs
