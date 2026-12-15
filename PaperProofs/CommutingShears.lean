import PaperProofs.ShiraiJet

namespace PaperProofs
variable {F : Type*} [Field F]

theorem qnum_mul (q : F) (p l : ℕ) :
    qnum p q * qnum l (q^p) = qnum (p*l) q := by
  by_cases h : q = 1
  · simp [h,qnum]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [← mul_assoc]
  simp only [qnum,mul_geom_sum,pow_mul]

def potential (p l : ℕ) (g q : F) :=
  -g*((1-1/(p:F)-1/(l:F))/(q-1)+1/(q^p-1)+1/(q^l-1))

def shear (H : F → F) (p : ℕ) (q : F) := (q-1)*(H q-H (q^p))

theorem rational_commute (H : F → F) (p l : ℕ) (q : F) :
    K (qnum p q) (shear H p q) * K (qnum l (q^p)) (shear H l (q^p)) =
    K (qnum l q) (shear H l q) * K (qnum p (q^l)) (shear H p (q^l)) := by
  have ep : q^p-1 = qnum p q*(q-1) := (geom_sum_mul q p).symm
  have el : q^l-1 = qnum l q*(q-1) := (geom_sum_mul q l).symm
  have e : qnum p q*qnum l (q^p)=qnum l q*qnum p (q^l) := by
    rw [qnum_mul,qnum_mul,Nat.mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K,shear]
  · rw [← pow_mul,← pow_mul,Nat.mul_comm l p,ep,el]
    linear_combination (q-1)*(H q-H (q^(p*l)))*e
  · exact e

def step (d b : F) : M F := !![1,b;0,d]

theorem disjoint {p : ℕ} {z : F} (hz : IsPrimitiveRoot z p) (hp : 1<p)
    (l : ℕ) (b c g : F) (h : qnum p z ∣ b) :
    step (qnum p z) b * step (qnum l (1:F)) (-((l:F)-1)*g) -
      step (qnum l (1:F)) c * step (qnum p z) b = !![0,-((l:F)-1)*g;0,0] := by
  rw [qnum_zero hz hp,zero_dvd_iff] at h
  subst b
  rw [qnum_zero hz hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step]

variable [CharZero F]

theorem defect {p l : ℕ} {z : F} (hz : IsPrimitiveRoot z p) (hp : 1<p)
    (hl : 1<l) (hc : l.Coprime p) (a b c g : F) :
    K (qnum p z) a * K (qnum l (1:F)) (-(1-1/(l:F))*g) -
      K (qnum l z) b * K (qnum p (z^l)) c = !![0,-((l:F)-1)*g;0,0] := by
  have hn : (l:F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [qnum_zero hz hp,qnum_zero (hz.pow_of_coprime _ hc) hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K,qnum]
  field_simp

theorem degree_classification {p : ℕ} (hp : 1<p) (l : ℕ) {k : ℤ} (hk : k≠0)
    (a b : F) :
    (1-(l:F)^k)*a=(1-(p:F)^k)*b ↔
      ∃! H : F, a=(1-(p:F)^k)*H ∧ b=(1-(l:F)^k)*H := by
  have h : 1-(p:F)^k ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : (p:ℚ)^k = 1 := by
      apply (Rat.cast_injective (α := F))
      simpa using he.symm
    exact hk ((zpow_eq_one_iff_right₀ (by positivity : (0:ℚ) ≤ p)
      (by exact_mod_cast (show p≠1 by omega))).mp hh)
  constructor
  · intro e
    refine ⟨a/(1-(p:F)^k),⟨by field_simp,?_⟩,?_⟩
    · field_simp
      linear_combination -e
    · intro y hy
      rw [hy.1]
      field_simp
  · rintro ⟨y,⟨rfl,rfl⟩,_⟩
    ring

/-- Coefficients through degree two of u*f(t)=c(u), u=exp(t)-1. -/
theorem jet_coefficients (a b c r s t : F)
    (h0 : a=r) (h1 : b=r/2+s) (h2 : b/2+c=r/6+s/2+t) :
    (b=a/2 ↔ s=0) ∧ c= -r/12+t := by
  constructor
  · rw [h0,h1]
    constructor <;> intro e <;> linear_combination e
  · linear_combination h2 - h1/2

theorem quadratic (j g H r t c : F) (hr : r=(1-1/j)*(-g))
    (ht : t=(1-j)*H) (hc : c= -r/12+t) :
    c=1/12*(1-1/j)*g+(1-j)*H := by rw [hc,hr,ht]; ring


def remainderTerm (n : ℕ) (x : F) :=
  -(∑ i ∈ Finset.range n, qnum i x) / ((n:F) * qnum n x)

theorem split_pole {x : F} {n : ℕ} (hn : (n:F)≠0) (hx : x^n≠1) :
    1/(x^n-1) = (1/(n:F))/(x-1)+remainderTerm n x := by
  have ht : qnum n x*(x-1)=x^n-1 := geom_sum_mul _ _
  have hv := mul_ne_zero_iff.mp (ht.symm ▸ sub_ne_zero.mpr hx :
    qnum n x * (x-1) ≠ 0)
  have he : (∑ i ∈ Finset.range n, qnum i x)*(x-1) = qnum n x-n := by
    rw [Finset.sum_mul]
    simp [qnum,geom_sum_mul,Finset.sum_sub_distrib]
  unfold remainderTerm
  rw [← ht]
  obtain ⟨h1,h2⟩ := hv
  field_simp
  linear_combination he

def native (p l : ℕ) (g x : F) :=
  (x-1)*(-g)*((1-1/(p:F)-1/(l:F))/(x-1)+1/(x^l-1)-
    remainderTerm p (x^p)-remainderTerm l (x^p))

theorem native_identity {p l : ℕ} (hp : 1<p) (hl : 1<l) (g x : F)
    (a : (x^p)^p≠1) (b : (x^p)^l≠1) :
    shear (potential p l g) p x = native p l g x := by
  have hp0 : (p:F)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l:F)≠0 := Nat.cast_ne_zero.mpr (by omega)
  unfold shear potential native
  rw [split_pole hp0 a,split_pole hl0 b]
  simp only [div_eq_mul_inv]
  ring

theorem native_denominators {p l : ℕ} (hp : 1<p) (hl : 1<l) (hc : l.Coprime p)
    {z : F} (hz : IsPrimitiveRoot z p) :
    z-1≠0 ∧ z^l-1≠0 ∧ (p:F)*qnum p (z^p)≠0 ∧ (l:F)*qnum l (z^p)≠0 := by
  refine ⟨sub_ne_zero.mpr (hz.ne_one hp),
    sub_ne_zero.mpr ((hz.pow_of_coprime _ hc).ne_one hp),?_⟩
  simp [hz.pow_eq_one,qnum,show p≠0 by omega,show l≠0 by omega]

def foreign (p l : ℕ) (g x : F) :=
  (x-1)*(-g)*((x^l-1)*((1-1/(p:F)-1/(l:F))/(x-1)+1/(x^p-1)-
    ((1-1/(p:F)-1/(l:F))/(x^p-1)+1/((x^p)^p-1)))+1-1/qnum p (x^l))

theorem foreign_identity (p l : ℕ) (g x : F) (a : x^l≠1) (_b : (x^l)^p≠1) :
    (x^l-1)*shear (potential p l g) p x = foreign p l g x := by
  have h : (x^l-1)*(1/((x^p)^l-1))=1/qnum p (x^l) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← geom_sum_mul (x^l) p]
    have hn := sub_ne_zero.mpr a
    simp only [qnum,one_div,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have e : (x^l-1)*(1/(x^l-1))=1 := by rw [one_div,mul_inv_cancel₀ (sub_ne_zero.mpr a)]
  unfold shear potential foreign
  linear_combination (x-1)*g*(h-e)

theorem foreign_nonzero {p l : ℕ} (hp : 1<p) (hl : 1<l) (hc : p.Coprime l)
    {z g : F} (hz : IsPrimitiveRoot z l) (hg : g≠0) :
    z-1≠0 ∧ z^p-1≠0 ∧ (z^p)^p-1≠0 ∧ qnum p (z^l)≠0 ∧ foreign p l g z ≠ 0 := by
  have h := hz.pow_of_coprime _ hc
  have hn : (p:F)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (p:F)≠1 := by exact_mod_cast (show p≠1 by omega)
  have hu : 1-1/(p:F)≠0 := sub_ne_zero.mpr (fun bad => he (by simpa using (div_eq_iff hn).mp bad.symm |>.symm))
  refine ⟨sub_ne_zero.mpr (hz.ne_one hl),sub_ne_zero.mpr (h.ne_one hl),
    sub_ne_zero.mpr ((h.pow_of_coprime _ hc).ne_one hl),?_⟩
  have e : qnum p (z^l)=(p:F) := by simp [hz.pow_eq_one,qnum]
  refine ⟨e.symm ▸ hn,?_⟩
  unfold foreign
  rw [e,hz.pow_eq_one]
  simpa only [sub_self,zero_mul,zero_add] using
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz.ne_one hl)) (neg_ne_zero.mpr hg)) hu

end PaperProofs
