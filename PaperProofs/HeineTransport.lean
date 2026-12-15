import PaperProofs.ShiraiJet
import Mathlib.LinearAlgebra.Matrix.Trace

namespace PaperProofs.Heine
variable {F : Type*} [Field F] {s r q x : F} {m D : ℕ}

def A (s r q x : F) : M F :=
  !![1,q-1;(q-1)*((1-s)*(1-r)/(1-q)^2)*x/(1-q*x),(1+(q-s-r)*x)/(1-q*x)]

def transport (D : ℕ) (s x : F) := A s (s^(D-1)) (s^D) x

theorem detA (hs : s*r=q) (hq : q≠1) (hx : 1-q*x≠0) :
    (A s r q x).det=(1-x)/(1-q*x) := by
  simp [A,Matrix.det_fin_two]
  have h := sub_ne_zero.mpr (Ne.symm hq)
  field_simp
  ring_nf
  grind

theorem transport_det (hD : 1 ≤ D) (hq : s^D≠1) (hx : 1-s^D*x≠0) :
    (transport D s x).det=(1-x)/(1-s^D*x) :=
  detA (by rw [← pow_succ',Nat.sub_add_cancel hD]) hq hx

theorem excluded (hd : 0<D) (hm : 0<m) (hg : 1<m.gcd D)
    (j : ℕ) (hj : 0<j) :
    (m ∣ D*(m/m.gcd D)) ∧ (m ∣ D*j ↔ m/m.gcd D ∣ j) ∧
    ¬ m ∣ D*(j-1)+1 ∧ ¬ m ∣ D*j-1 := by
  have g := Nat.gcd_dvd_left m D
  have d := Nat.gcd_dvd_right m D
  have G : 0 < m.gcd D := by omega
  have H (i : ℕ) : m ∣ D*i ↔ m/m.gcd D ∣ i := by
    have e : D*i=m.gcd D*(D/m.gcd D*i) := by rw [← mul_assoc,Nat.mul_div_cancel' d]
    rw [e]
    conv_lhs => lhs; rw [← Nat.mul_div_cancel' g]
    rw [Nat.mul_dvd_mul_iff_left G]
    exact ⟨(Nat.coprime_div_gcd_div_gcd G).dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h _⟩
  refine ⟨(H _).mpr dvd_rfl,H _,?_,?_⟩
  · intro h
    have e := (Nat.dvd_add_right (dvd_mul_of_dvd_left d (j-1))).mp (g.trans h)
    exact (by omega : m.gcd D ≠ 1) (Nat.eq_one_of_dvd_one e)
  · intro h
    have e := Nat.dvd_sub (dvd_mul_of_dvd_left d j) (g.trans h)
    rw [show D*j-(D*j-1)=1 by have := Nat.mul_pos hd hj; omega,Nat.dvd_one] at e <;> omega

def fac (s r q : F) (n : ℕ) := (1-s*q^n)*(1-r*q^n)

def coeff (s r q : F) : ℕ → F
  | 0 => 1
  | n+1 => coeff s r q n * fac s r q n / (1-q^(n+1))^2

def R (s r q : F) (n : ℕ) (x : F) :=
  ∑ i ∈ Finset.range (n+1), coeff s r q i*x^i

def V (s r q : F) (n : ℕ) (x : F) : Fin 2 → F :=
  ![R s r q n x,(R s r q n (q*x)-R s r q n x)/(q-1)]

theorem first_zero (hs : IsPrimitiveRoot s m) (hm : 1<m) (hd : 0<D)
    (hc : D.Coprime m) :
    ∃ n, n+1<m ∧ fac s (s^(D-1)) (s^D) n=0 ∧
      ∀ i<n, fac s (s^(D-1)) (s^D) i ≠ 0 := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hq := hs.pow_of_coprime D hc
  obtain ⟨i,hi,he⟩ := hq.eq_pow_of_pow_eq_one hs.pow_eq_one
  have h : ∃ n, n+1<m ∧ fac s (s^(D-1)) (s^D) n=0 := by
    cases i with
    | zero => exact (hs.ne_one hm (by simpa using he.symm)).elim
    | succ i =>
      refine ⟨i,hi,?_⟩
      have es : s ≠ 0 := hs.ne_zero (by omega)
      have hr : s^(D-1)*(s^D)^i=1 := by
        apply mul_left_cancel₀ es
        rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hd,← pow_succ',he,mul_one]
      simp [fac,hr]
  refine ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,?_⟩
  intro i hi he
  exact Nat.find_min h hi ⟨lt_trans (Nat.succ_lt_succ hi) (Nat.find_spec h).1,he⟩

theorem leading {n : ℕ} (hq : IsPrimitiveRoot q m) (hn : n<m)
    (hf : ∀ i<n, fac s r q i ≠ 0) : coeff s r q n ≠ 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    exact div_ne_zero (mul_ne_zero (ih (by omega) (fun i hi => hf i (by omega)))
      (hf n (by omega))) (pow_ne_zero _ (sub_ne_zero.mpr
        (hq.pow_ne_one_of_pos_of_lt (by omega) hn).symm))

theorem heine {n : ℕ} (hq : IsPrimitiveRoot q m) (hn : n<m)
    (hf : fac s r q n=0) (x : F) :
    R s r q n x - 2*R s r q n (q*x) + R s r q n (q*(q*x)) =
    x*(R s r q n x - (s+r)*R s r q n (q*x) + s*r*R s r q n (q*(q*x))) := by
  have e : (∑ i ∈ Finset.range (n+1), (1-q^i)^2*coeff s r q i*x^i) =
      ∑ i ∈ Finset.range (n+1), x*fac s r q i*coeff s r q i*x^i := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => x*fac s r q i*coeff s r q i*x^i)]
    simp only [pow_zero,sub_self,zero_pow (by decide : 2≠0),zero_mul,hf,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have h := sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
      (by have := Finset.mem_range.mp hi; omega)).symm
    rw [coeff, mul_div_cancel₀ _ (pow_ne_zero 2 h)]
    ring
  unfold R
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) (e.trans (Finset.sum_congr rfl ?_))
  · intro i _; simp only [mul_pow]; ring
  · intro i _; simp only [mul_pow,fac]; ring

open Matrix

def C (s r q x : F) : ℕ → M F
  | 0 => 1
  | n+1 => A s r q (q^n*x) * C s r q x n

theorem shift {n : ℕ} (hq : IsPrimitiveRoot q m) (hm : 1<m) (hn : n<m)
    (hf : fac s r q n=0) (hs : s*r=q) (hx : 1-q*x≠0) :
    A s r q x *ᵥ V s r q n x = V s r q n (q*x) := by
  have h := heine hq hn hf x
  have h1 := sub_ne_zero.mpr (hq.ne_one hm)
  have h2 := sub_ne_zero.mpr (hq.ne_one hm).symm
  ext i
  fin_cases i <;> simp [A,V,mulVec,dotProduct,Fin.sum_univ_two]
  · field_simp
    <;> ring
  · rw [hs] at h
    rw [show (1-q)^2=(q-1)^2 by ring]
    field_simp
    grind

theorem away (hq : IsPrimitiveRoot q m) (hx : x^m≠1) (i : ℕ) :
    1-q^i*x≠0 := by
  intro e
  apply hx
  have t := congrArg (fun z : F => z^m) (sub_eq_zero.mp e)
  have hh : (q^i)^m=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hq.pow_eq_one,one_pow]
  simpa [mul_pow,hh] using t.symm

theorem iterate {n : ℕ} (hq : IsPrimitiveRoot q m) (hm : 1<m) (hn : n<m)
    (hf : fac s r q n=0) (hs : s*r=q) (hx : x^m≠1) (i : ℕ) :
    C s r q x i *ᵥ V s r q n x = V s r q n (q^i*x) ∧
    (C s r q x i).det=(1-x)/(1-q^i*x) := by
  induction i with
  | zero =>
    have h : 1-x≠0 := by simpa using away hq hx 0
    simp [C,div_self h]
  | succ i ih =>
    have h : 1-q*(q^i*x)≠0 := by rw [← mul_assoc,← pow_succ']; exact away hq hx _
    rw [C, pow_succ', mul_assoc]
    constructor
    · rw [← mulVec_mulVec,ih.1,shift hq hm hn hf hs h]
    · rw [det_mul,detA hs (hq.ne_one hm) h,ih.2]
      have h' := away hq hx i
      field_simp

theorem nonzero [CharZero F] {n : ℕ} (hq : IsPrimitiveRoot q m) (hm : 1<m) (hn : n<m)
    (hf : fac s r q n=0) (hs : s*r=q) (hx : x^m≠1) : V s r q n x ≠ 0 := by
  intro e
  have van (i : ℕ) : R s r q n (q^i*x)=0 := by
    have t := (iterate hq hm hn hf hs hx i).1
    rw [e,mulVec_zero] at t
    exact (congrFun t 0).symm
  have z : (∑ i ∈ Finset.range m, R s r q n (q^i*x)) = 0 := by simp [van]
  unfold R at z
  rw [Finset.sum_comm, Finset.sum_range_succ'] at z
  have kill (j : ℕ) (hj : j ∈ Finset.range n) :
      ∑ i ∈ Finset.range m, coeff s r q (j+1)*(q^i*x)^(j+1) = 0 := by
    have h : q^(j+1)≠1 := hq.pow_ne_one_of_pos_of_lt (by omega)
      (by have := Finset.mem_range.mp hj; omega)
    have t : qnum m (q^(j+1))=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      rw [qnum,geom_sum_mul,← pow_mul,Nat.mul_comm,pow_mul,hq.pow_eq_one,one_pow]
      ring
    simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    rw [show (∑ i ∈ Finset.range m,(q^i)^(j+1))=0 by
          simp_rw [← pow_mul,Nat.mul_comm _ (j+1),pow_mul]; exact t]
    ring
  rw [Finset.sum_eq_zero kill] at z
  simp [coeff] at z
  omega

theorem curvature [CharZero F] {n : ℕ} (hq : IsPrimitiveRoot q m) (hm : 1<m)
    (hn : n<m) (hf : fac s r q n=0) (hs : s*r=q) (hx : x^m≠1) :
    let T := C s r q x m
    T *ᵥ V s r q n x = V s r q n x ∧ T.det=1 ∧ T.trace=2 ∧ (T-1)^2=0 := by
  have h := iterate hq hm hn hf hs hx m
  have h0 : 1-x≠0 := by simpa using away hq hx 0
  rw [hq.pow_eq_one,one_mul,div_self h0] at h
  refine ⟨h.1,h.2,?_⟩
  generalize he : C s r q x m = T at *
  have hv := nonzero hq hm hn hf hs hx
  generalize V s r q n x = v at *
  have a := congrFun h.1 0
  have b := congrFun h.1 1
  have d := h.2
  simp [mulVec,dotProduct,Fin.sum_univ_two,det_fin_two] at a b d
  have t : T 0 0 + T 1 1 = 2 := by
    by_contra ht
    apply hv
    ext i
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    fin_cases i <;> simp only [Pi.zero_apply,mul_zero]
    · change (T 0 0 + T 1 1 - 2)*v 0 = 0
      linear_combination (1-T 1 1)*a + T 0 1*b + v 0*d
    · change (T 0 0 + T 1 1 - 2)*v 1 = 0
      linear_combination (1-T 0 0)*b + T 1 0*a + v 1*d
  refine ⟨by rw [trace_fin_two]; exact t,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · linear_combination T 0 0*t - d
  · linear_combination T 0 1*t
  · linear_combination T 1 0*t
  · linear_combination T 1 1*t - d

theorem origin [CharZero F] (hq : IsPrimitiveRoot q m) (hm : 1<m) (s r : F) :
    C s r q 0 m = U ((m:F)*(q-1)) ∧ C s r q 0 m ≠ 1 := by
  have e (i : ℕ) : C s r q 0 i = U ((i:F)*(q-1)) := by
    induction i with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [C,U,Matrix.one_apply]
    | succ i ih =>
      rw [C,ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A,U] <;> ring
  refine ⟨e m,?_⟩
  rw [e]
  intro bad
  have t := congrArg (fun T : M F => T 0 1) bad
  simp [U,Matrix.one_apply,hq.ne_one hm,show m≠0 by omega,sub_eq_zero] at t


noncomputable def truncPoly (s r q : F) (n : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.range (n+1), Polynomial.C (coeff s r q i)*Polynomial.X^i

theorem poly_eval (s r q x : F) (n : ℕ) :
    (truncPoly s r q n).eval x = R s r q n x := by
  simp [truncPoly,Polynomial.eval_finsetSum,R]

theorem exact_degree {n : ℕ} (hq : IsPrimitiveRoot q m) (hn : n<m)
    (hf : ∀ i<n, fac s r q i ≠ 0) : (truncPoly s r q n).natDegree = n := by
  induction n with
  | zero => simp [truncPoly]
  | succ n ih =>
    have e := ih (by omega) (fun i hi => hf i (by omega))
    have d := Polynomial.natDegree_C_mul_X_pow (n+1) _ (leading hq hn hf)
    unfold truncPoly at *
    rw [Finset.sum_range_succ, Polynomial.natDegree_add_eq_right_of_natDegree_lt
      (by rw [e,d]; omega),d]

theorem unique_line {T : M F} {v w : Fin 2 → F} (ht : T ≠ 1)
    (hv : v ≠ 0) (a : T *ᵥ v=v) (b : T *ᵥ w=w) :
    ∃ c : F, w=c • v := by
  have cross : v 0*w 1-v 1*w 0=0 := by
    by_contra h
    apply ht
    ext i j
    have e := congrFun a i
    have f := congrFun b i
    simp [mulVec,dotProduct,Fin.sum_univ_two] at e f
    apply mul_left_cancel₀ h
    fin_cases j
    · change _ * T i 0 = _ * (1 : M F) i 0
      have u : v i = (1 : M F) i 0*v 0+(1 : M F) i 1*v 1 := by
        simpa [mulVec,dotProduct,Fin.sum_univ_two] using (congrFun (one_mulVec v) i).symm
      have t : w i = (1 : M F) i 0*w 0+(1 : M F) i 1*w 1 := by
        simpa [mulVec,dotProduct,Fin.sum_univ_two] using (congrFun (one_mulVec w) i).symm
      linear_combination w 1*(e+u)-v 1*(f+t)
    · change _ * T i 1 = _ * (1 : M F) i 1
      have u := congrFun (one_mulVec v) i
      have t := congrFun (one_mulVec w) i
      simp only [mulVec,dotProduct,Fin.sum_univ_two] at u t
      linear_combination v 0*(f-t)-w 0*(e-u)
  by_cases z : v 0=0
  · have u : v 1≠0 := by
      intro h; apply hv; ext i; fin_cases i <;> simp [h,z]
    refine ⟨w 1/v 1,?_⟩
    ext i
    fin_cases i <;> simp [z,u] <;> grind
  · refine ⟨w 0/v 0,?_⟩
    ext i
    fin_cases i <;> simp [z] <;> field_simp <;> grind

end PaperProofs.Heine
