import PaperProofs.OrbitBlocks
import PaperProofs.ShiraiJet
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace PaperProofs.Fundamental
open PowerSeries
variable {K : Type*} [Field K]

def term (a b q : K) (n : ℕ) :=
  ∏ i ∈ Finset.range n, ((1-a*q^i)*(1-b*q^i))/(1-q^(i+1))^2

def w (x : K) := x/(1-x)
def harm (a b q : K) (n : ℕ) :=
  (q-1)*∑ i ∈ Finset.range n, (2*w (q^(i+1))-w (a*q^i)-w (b*q^i))

structure Good (a b q : K) : Prop where
  prod : a*b = q
  nt : ∀ i : ℕ, q^(i+1) ≠ 1
  left : ∀ i : ℕ, a*q^i ≠ 1
  right : ∀ i : ℕ, b*q^i ≠ 1

variable {a b q : K}

theorem scalar_step (u v z t A B : K) (hu : u ≠ 1) (hv : v ≠ 1) (hz : z ≠ 1) :
    let A' := A * ((1-u)*(1-v)/(1-z)^2)
    let B' := B + t*(2*w z-w u-w v)
    A' - 2*(z*A') + z*(z*A') = A - (u+v)*A + u*v*A ∧
    A'*B' - 2*(z*(A'*B'+t*A')) + z*(z*(A'*B'+2*t*A')) =
      A*B - (u+v)*(A*B+t*A) + u*v*(A*B+2*t*A) := by
  have h₁ := sub_ne_zero.mpr hu.symm
  have h₂ := sub_ne_zero.mpr hv.symm
  have h₃ := sub_ne_zero.mpr hz.symm
  dsimp only [w]
  constructor <;> field_simp <;> ring

def F (a b q : K) := mk (term a b q)
def G (a b q : K) := mk (fun i => term a b q i * harm a b q i)

def Heine (a b q : K) (f g h : PowerSeries K) :=
  (1-C q*X)*h = (2-C (a+b)*X)*g - (1-X)*f

theorem series_step (f g h : PowerSeries K)
    (h0 : coeff 0 f - 2*coeff 0 g + coeff 0 h = 0)
    (hs : ∀ n : ℕ, coeff (n+1) f - 2*coeff (n+1) g + coeff (n+1) h =
      coeff n f - (a+b)*coeff n g + q*coeff n h) : Heine a b q f g h := by
  unfold Heine
  simp only [sub_mul,one_mul,two_mul,mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [map_sub,map_add (coeff 0),coeff_C_mul,coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,mul_zero,zero_mul]
    rw [coeff_zero_eq_constantCoeff] at h0
    linear_combination h0
  | succ n =>
    simp only [map_sub,map_add (coeff (n+1)),coeff_C_mul,coeff_succ_X_mul]
    linear_combination hs n

theorem equations (h : Good a b q) :
    let S := rescale q
    let T := C (q-1)
    let f := F a b q
    let g := G a b q
    Heine a b q f (S f) (S (S f)) ∧
    Heine a b q g (S g+T*S f) (S (S g)+2*T*S (S f)) := by
  have step (n : ℕ) := scalar_step _ _ _ (q-1) (term a b q n) (harm a b q n)
    (h.left n) (h.right n) (h.nt n)
  have e (n : ℕ) : term a b q (n+1) = term a b q n *
      ((1-a*q^n)*(1-b*q^n)/(1-q^(n+1))^2) := Finset.prod_range_succ _ _
  have l (n : ℕ) : harm a b q (n+1) =
      harm a b q n + (q-1)*(2*w (q^(n+1))-w (a*q^n)-w (b*q^n)) := by
    rw [harm,Finset.sum_range_succ,mul_add]; rfl
  dsimp only
  constructor
  · apply series_step
    · simp [F,coeff_rescale,term]; ring
    intro n
    simp only [F,coeff_mk,coeff_rescale,e]
    rw [(step n).1]
    linear_combination q^(2*n)*term a b q n*h.prod
  · apply series_step
    · simp only [F,G,map_add (coeff 0),two_mul,add_mul,coeff_C_mul,coeff_rescale,coeff_mk]
      simp [harm,term]; ring
    intro n
    simp only [F,G,map_add,two_mul,add_mul,coeff_C_mul,coeff_rescale,coeff_mk,e,l]
    have H := (step n).2
    rw [show a*q^n*(b*q^n) = q*(q^n*q^n) by rw [mul_mul_mul_comm,h.prod]] at H
    linear_combination H

theorem S_const (r q : K) : rescale q (C r) = C r := by
  ext n
  cases n <;> simp [coeff_rescale,coeff_C]

theorem invariant (h : Good a b q) (V : PowerSeries K) (hv : rescale q V = V) :
    V = C (constantCoeff V) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have H := congrArg (coeff (n+1)) hv
    rw [coeff_rescale] at H
    have H' := sub_ne_zero.mpr (h.nt n)
    rw [coeff_C,ite_eq_right (by omega)]
    exact (mul_eq_zero.mp (show (q^(n+1)-1)*coeff (n+1) V = 0 by
      rw [sub_mul,H,one_mul,sub_self])).resolve_left H'

def cas (q : K) (f g : PowerSeries K) :=
  f * (rescale q g + C (q-1)*rescale q f) - g * rescale q f

theorem cas_shift (h : Good a b q) :
    let f := F a b q
    let g := G a b q
    (1-X)*cas q f g = C (q-1) := by
  obtain ⟨hf,hg⟩ := equations h
  unfold Heine at hf hg
  have H : rescale q ((1-X)*cas q (F a b q) (G a b q)) =
      (1-X)*cas q (F a b q) (G a b q) := by
    unfold cas
    simp only [map_mul (rescale q),map_sub (rescale q),map_add (rescale q),map_one,rescale_X,S_const]
    linear_combination
      rescale q (F a b q) * hg - (rescale q (G a b q)+C (q-1)*rescale q (F a b q)) * hf
  dsimp only
  rw [invariant h _ H]
  have H₀ (v : PowerSeries K) : constantCoeff (rescale q v) = constantCoeff v := by
    simp only [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul]
  simp [cas,H₀,F,G,term,harm]

def delta (q : K) (f : PowerSeries K) :=
  mk (fun i => qnum i q * coeff i f)

theorem delta_eq (q : K) (f : PowerSeries K) :
    C (q-1) * delta q f = rescale q f - f := by
  ext i
  rw [coeff_C_mul,delta,coeff_mk,← mul_assoc,qnum,mul_geom_sum,map_sub,coeff_rescale]
  ring

def N (a b q : K) : M (PowerSeries K) :=
  !![F a b q,G a b q;delta q (F a b q),delta q (G a b q)+rescale q (F a b q)]

theorem Good.ne (h : Good a b q) : C (q-1) ≠ (0 : PowerSeries K) := by
  intro he
  have H := congrArg constantCoeff he
  rw [constantCoeff_C,map_zero] at H
  exact h.nt 0 (by rw [pow_one,sub_eq_zero.mp H])

theorem wronskian (h : Good a b q) (L : PowerSeries K) :
    (1-X)*(N a b q).det = 1 ∧ (N a b q * U L).det = (N a b q).det := by
  constructor
  · apply mul_left_cancel₀ h.ne
    rw [mul_one]
    conv => rhs; rw [← cas_shift h]
    simp only [N,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,cas]
    linear_combination
      (1-X)*F a b q*delta_eq q (G a b q) - (1-X)*G a b q*delta_eq q (F a b q)
  · rw [Matrix.det_mul]
    simp [U,Matrix.det_fin_two]

def lower (a b q : K) := C ((1-a)*(1-b)/(q-1))

theorem lower_identity (h : Good a b q) :
    C (q-1)*lower a b q = 1+C q-C (a+b) := by
  have hn : q ≠ 1 := by simpa using h.nt 0
  rw [lower,← map_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
  rw [show (1-a)*(1-b) = 1+q-(a+b) by linear_combination h.prod]
  simp

theorem row (H : Good a b q) {f g h d e : PowerSeries K}
    (he : Heine a b q f g h)
    (hu : C (q-1) * d = g-f) (hv : C (q-1) * e = h-g) :
    (1-C q*X)*e = lower a b q*X*f + (1+(C q-C (a+b))*X)*d := by
  apply mul_left_cancel₀ H.ne
  unfold Heine at he
  linear_combination he + (1-C q*X)*hv - (1+(C q-C (a+b))*X)*hu -
    X*f*lower_identity H

def transport (a b q : K) : M (PowerSeries K) :=
  let v := (1-C q*X : PowerSeries K)⁻¹
  !![1,C (q-1);v*lower a b q*X,v*(1+(C q-C (a+b))*X)]

theorem shift (h : Good a b q) :
    transport a b q * N a b q = (N a b q).map (rescale q) * U (C (q-1)) := by
  let f := F a b q
  let g := G a b q
  let T := C (q-1)
  let S := rescale q
  have d (v : PowerSeries K) : T*delta q v = S v-v := delta_eq q v
  have e (v : PowerSeries K) : T*S (delta q v) = S (S v)-S v := by
    simpa only [map_mul,map_sub (rescale q),S_const] using congrArg (rescale q) (delta_eq q v)
  have he : T*(delta q g+S f) = S g+T*S f-g := by rw [mul_add,d]; ring
  have he' : T*(S (delta q g)+S (S f)+T*S (delta q f)) =
      S (S g)+2*T*S (S f)-(S g+T*S f) := by
    linear_combination e g + T*e f
  obtain ⟨hf,hg⟩ := equations h
  have H := row h hf (d f) (e f)
  have H' := row h hg he he'
  let v := (1-C q*X : PowerSeries K)⁻¹
  have hv : v*(1-C q*X) = 1 := by
    exact PowerSeries.inv_mul_cancel _ (by simp)
  have h₁ : v*(lower a b q*X*f + (1+(C q-C (a+b))*X)*delta q f) = S (delta q f) := by
    rw [← H,← mul_assoc,hv,one_mul]
  have h₂ : v*(lower a b q*X*g + (1+(C q-C (a+b))*X)*(delta q g+S f)) =
      S (delta q g)+S (S f)+T*S (delta q f) := by
    rw [← H',← mul_assoc,hv,one_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,transport,N,U,← show T = C (q-1) from rfl,
      ← show f = F a b q from rfl,← show g = G a b q from rfl]
  · linear_combination d f
  · linear_combination he
  · rw [map_add C] at h₁
    linear_combination h₁
  · rw [map_add C] at h₂
    linear_combination h₂

theorem logarithmic_shift (h : Good a b q) (L : PowerSeries K) :
    transport a b q * (N a b q * U L) =
    (N a b q).map (rescale q) * U (L+C (q-1)) := by
  rw [← Matrix.mul_assoc,shift h,Matrix.mul_assoc]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem parameters {s : K} {D h : ℕ} (hh : 0 < h) (hd : h < D)
    (hs : ∀ i : ℕ, 0 < i → s^i ≠ 1) : Good (s^h) (s^(D-h)) (s^D) where
  prod := by rw [← pow_add,Nat.add_sub_of_le hd.le]
  nt i := by rw [← pow_mul]; apply hs; exact Nat.mul_pos (by omega) (by omega)
  left i := by rw [← pow_mul,← pow_add]; apply hs; omega
  right i := by rw [← pow_mul,← pow_add]; apply hs; omega

theorem disk {s : ℂ} {D h : ℕ} (hh : 0 < h) (hd : h < D)
    (hs : ‖s‖ < 1) : Good (s^h) (s^(D-h)) (s^D) := by
  apply parameters hh hd
  intro i hi he
  have H := pow_lt_one₀ (norm_nonneg s) hs hi.ne'
  rw [← norm_pow,he,norm_one] at H
  exact lt_irrefl _ H

theorem coefficients (D h n : ℕ) (s : ℂ) :
    coeff n (F (s^h) (s^(D-h)) (s^D)) = Orbit.A D h n s ∧
    coeff n (G (s^h) (s^(D-h)) (s^D)) = Orbit.A D h n s * Orbit.B D h n s := by
  have E (i j : ℕ) : s^(D*i+j) = s^j*(s^D)^i := by rw [pow_add,pow_mul,mul_comm]
  simp only [F,G,coeff_mk,term,harm,w,Orbit.A,Orbit.B,Orbit.W,E,pow_succ,
    mul_comm (s^D),and_self]

theorem commute_expand (p : ℕ) (hp : p ≠ 0) (f : PowerSeries K) :
    rescale q (expand p hp f) = expand p hp (rescale (q^p) f) := by
  ext n
  by_cases hn : p ∣ n
  · obtain ⟨k,rfl⟩ := hn
    simp [coeff_rescale,coeff_expand_mul,pow_mul]
  · simp [coeff_rescale,coeff_expand_of_not_dvd _ _ _ hn]

theorem invertible (h : Good a b q) : IsUnit (N a b q) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_dvd_one ⟨1-X, by rw [mul_comm]; exact (wronskian h 0).1.symm⟩)

section
variable {R : Type*} [CommRing R]

theorem horizontal_aux (σ : M R →+* M R) (A B Y Z P T T' J : M R)
    (hu : IsUnit Z) (hf : A*Y = σ Y*T) (hg : B*Z = σ Z*T')
    (hk : T*J = J*T') (hs : σ J = J) (hp : P*Z = Y*J) :
    A*P = σ P*B := by
  apply hu.mul_left_inj.mp
  rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,hf,Matrix.mul_assoc,hk,
    ← Matrix.mul_assoc,Matrix.mul_assoc (σ P),hg,← Matrix.mul_assoc (σ P),
    ← map_mul,hp,map_mul,hs]

theorem intertwine (x d c : R) :
    U x * PaperProofs.K d c = PaperProofs.K d c * U (x*d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U,PaperProofs.K,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
end

def pull (p : ℕ) (hp : p ≠ 0) : M (PowerSeries K) →+* M (PowerSeries K) :=
  (expand p hp).toRingHom.mapMatrix

def phi (a b q a' b' c : K) (p : ℕ) (hp : p ≠ 0) :=
  N a b q * PaperProofs.K (C (qnum p q)) (C c) * (pull p hp (N a' b' (q^p)))⁻¹

set_option maxHeartbeats 600000 in
theorem horizontal {a' b' : K} {p : ℕ} (hp : p ≠ 0) (h : Good a b q)
    (h' : Good a' b' (q^p)) (c : K) :
    transport a b q * phi a b q a' b' c p hp =
      (rescale q).mapMatrix (phi a b q a' b' c p hp) *
        pull p hp (transport a' b' (q^p)) := by
  have hu := (invertible h').map (pull p hp)
  refine horizontal_aux (rescale q).mapMatrix (transport a b q) (pull p hp (transport a' b' (q^p)))
    (N a b q) (pull p hp (N a' b' (q^p))) (phi a b q a' b' c p hp) (U (C (q-1))) (U (C (q^p-1)))
    (PaperProofs.K (C (qnum p q)) (C c)) hu (shift h) ?_ ?_ ?_ ?_
  · rw [← map_mul,shift h',map_mul]
    congr 1
    · apply Matrix.ext
      intro i j
      exact (commute_expand p hp _).symm
    · apply Matrix.ext
      intro i j
      change expand p hp (U (C (q^p-1)) i j) = _
      fin_cases i <;> fin_cases j <;> simp [U,expand_C]
  · rw [intertwine,← map_mul,qnum,mul_geom_sum]
  · apply Matrix.ext
    intro i j
    change rescale q (PaperProofs.K (C (qnum p q)) (C c) i j) = _
    fin_cases i <;> fin_cases j <;> simp only [PaperProofs.K,Matrix.of_apply]
    all_goals simp [S_const]
  · rw [phi,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one]

end PaperProofs.Fundamental
