import PaperProofs.Fundamental

noncomputable section
namespace PaperProofs.IntegralFrame

variable {R : Type*} [CommRing R]

structure Data (R : Type*) [CommRing R] where
  f : Rˣ
  w : Rˣ
  slope : R

def V (a : Data R) : M R := !![a.f,0;a.slope,↑a.w⁻¹ * ↑a.f⁻¹]
def J (a : Data R) : M R := !![0,a.w;1,0]
def change (a : Data R) : M R := U (-(a.w:R)*a.slope*↑a.f⁻¹) * J a
def anti (a : Data R) : M R := !![0,↑a.f⁻¹;↑a.f,0]
def Phi (a b : Data R) (d z : R) := V a * K d z * (V b)⁻¹
def ordered (a b : Data R) (d z : R) := J a * Phi a b d z * (J b)⁻¹

theorem detV (a : Data R) : (V a).det = (↑a.w⁻¹ : R) := by
  simp [V,Matrix.det_fin_two,mul_comm (a.f : R),mul_assoc]

theorem detJ (a : Data R) : (J a).det = -(a.w:R) := by simp [J,Matrix.det_fin_two]

theorem basis (a : Data R) : change a * V a = anti a := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [change,J,V,U,anti,Matrix.mul_apply,Fin.sum_univ_two,mul_assoc]


theorem involution (a : Data R) : anti a * anti a = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [anti,Matrix.mul_apply,Fin.sum_univ_two]

theorem units (a : Data R) : IsUnit (V a) ∧ IsUnit (J a) ∧ IsUnit (change a) := by
  simp only [Matrix.isUnit_iff_isUnit_det,detV,detJ,change,Matrix.det_mul]
  simp [U,Matrix.det_fin_two]

theorem ordered_det (a b : Data R) (d z : R) : (ordered a b d z).det = d := by
  have E : ordered a b d z * J b * V b = J a * V a * K d z := by
    rw [ordered,Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (units b).2.1),Phi,← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp (units b).1),Matrix.mul_assoc]
  have H := congrArg Matrix.det E
  simp only [Matrix.det_mul,detJ,detV] at H
  simp [mul_assoc,K,Matrix.det_fin_two] at H ⊢
  linear_combination -H

theorem unit_root (a b : Data R) (d z : R) :
    change a * Phi a b d z * (change b)⁻¹ =
      !![d*(b.f:R)*↑a.f⁻¹,0;d*(a.f:R)*↑b.f*z,(a.f:R)*↑b.f⁻¹] := by
  have H : (V b)⁻¹ * (change b)⁻¹ = anti b := by
    have H' := involution b
    conv at H' => lhs; lhs; rw [← basis b]
    apply (units b).1.mul_right_inj.mp
    apply (units b).2.2.mul_right_inj.mp
    rw [← Matrix.mul_assoc (V b),Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (units b).1),Matrix.one_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (units b).2.2),← Matrix.mul_assoc,H']
  rw [Phi,Matrix.mul_assoc,Matrix.mul_assoc _ (V b)⁻¹,H,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,basis]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [anti,K,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem reduction {S : Type*} [CommRing S] (ρ : R →+* S) (a b : Data R)
    (d z : R) (hd : ρ d = 0) :
    ρ.mapMatrix (Phi a b d z) =
      ρ.mapMatrix (V a) * diag 0 * ρ.mapMatrix (V b)⁻¹ := by
  have H : ρ.mapMatrix (K d z) = diag 0 := by
    apply Matrix.ext
    intro i j
    change ρ (K d z i j) = _
    fin_cases i <;> fin_cases j <;> simp [K,diag,hd]
  rw [Phi,map_mul,map_mul,H]

theorem descent (a b : Data R) (d c q q' z : R)
    (hz : d*z = d*q-q'+d*c) :
    V a * U q * K d c = Phi a b d z * (V b * U q') := by
  have E : U q * K d c = K d z * U q' := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U,K,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination -hz
  rw [Phi,← Matrix.mul_assoc _ (V b),Matrix.nonsing_inv_mul_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (units b).1),Matrix.mul_assoc,E,Matrix.mul_assoc]

theorem hodge (a b : Data R) (d z : R) :
    ∀ i, d ∣ Phi a b d z i 1 := by
  have H : Phi a b d z * V b = V a * K d z := by
    rw [Phi,Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (units b).1)]
  intro i
  have h := congrArg (fun M : M R => M i 1) H
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h
  have h' : Phi a b d z i 1 * (↑b.w⁻¹ * ↑b.f⁻¹) = V a i 0 * (d*z) + V a i 1 * d := by
    simpa [V,K] using h
  refine ⟨(V a i 0*z + V a i 1)*((b.f:R)*↑b.w),?_⟩
  have e := congrArg (fun x : R => x*((b.f:R)*↑b.w)) h'
  simp [mul_assoc] at e
  linear_combination e

open PowerSeries Fundamental

def seriesData (f g : PowerSeries R) (hf : IsUnit f) : Data (PowerSeries R) where
  f := hf.unit
  w := (show IsUnit (1-X : PowerSeries R) from PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp)).unit
  slope := g

variable {L : Type*} [Field L] {a b q : L}

theorem period_unit (a b q : L) : IsUnit (F a b q) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [F,term]

def seriesFrame (a b q : L) :=
  seriesData (F a b q) (delta q (F a b q)) (period_unit a b q)

theorem split (h : Good a b q) (z : PowerSeries L) (hz : z*F a b q = G a b q) :
    N a b q = V (seriesFrame a b q) * U z := by
  let A := seriesFrame a b q
  have E : (A.f : PowerSeries L) = F a b q := rfl
  have W : (A.w : PowerSeries L) = 1-X := rfl
  have S : A.slope = delta q (F a b q) := rfl
  have H := (wronskian h 0).1
  simp [N,Matrix.det_fin_two,← hz] at H
  change _ = V A * U z
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [N,V,U,Matrix.mul_apply,Fin.sum_univ_two,E,S]
  · rw [← hz,mul_comm]
  · apply (A.w.isUnit.mul A.f.isUnit).mul_right_inj.mp
    have hu : ((A.w:PowerSeries L) * ↑A.f) * ((↑A.w⁻¹) * ↑A.f⁻¹) = 1 := by
      rw [mul_mul_mul_comm]; simp
    rw [mul_add _ (delta q (F a b q) * z),hu,W,E]
    rw [← hz]
    linear_combination H

def pulled (a : Data R) (ρ : R →+* R) : Data R :=
  ⟨Units.map ρ.toMonoidHom a.f,Units.map ρ.toMonoidHom a.w,ρ a.slope⟩

theorem V_map (a : Data R) (ρ : R →+* R) : ρ.mapMatrix (V a) = V (pulled a ρ) := by
  apply Matrix.ext
  intro i j
  change ρ (V a i j) = _
  fin_cases i <;> fin_cases j <;> simp [pulled,V]

theorem phi_eq {p : ℕ} (hp : p ≠ 0) {a' b' : L} (c : L) (h : Good a b q)
    (h' : Good a' b' (q^p)) (z z' r : PowerSeries L)
    (hz : z * F a b q = G a b q) (hz' : z' * F a' b' (q^p) = G a' b' (q^p))
    (hr : C (qnum p q) * r = C (qnum p q) * z - expand p hp z') :
    phi a b q a' b' c p hp = Phi (seriesFrame a b q)
      (pulled (seriesFrame a' b' (q^p)) (expand p hp).toRingHom) (C (qnum p q)) (r + C c) := by
  have hu := (invertible h').map (pull p hp)
  apply hu.mul_left_inj.mp
  rw [phi,Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    split h z hz,split h' z' hz',map_mul]
  have HE : pull p hp (U z') = U (expand p hp z') := by
    apply Matrix.ext
    intro i j
    change expand p hp (U z' i j) = _
    fin_cases i <;> fin_cases j <;> simp [U]
  rw [HE,pull,V_map]
  apply descent
  rw [mul_add,hr]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def blocks (π : Equiv.Perm ι) (v : ι → M R) : Matrix ι ι (M R) :=
  Matrix.of (fun i j => if π i = j then v i else 0)

theorem blocks_mul (π : Equiv.Perm ι) (v w : ι → M R) :
    blocks π v * blocks π.symm w = Matrix.diagonal (fun i => v i * w (π i)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (π i)]
  · by_cases h : i = j <;> simp [blocks,h]
  · intro k _ h
    simp [blocks,Ne.symm h]
  · simp

theorem block_unit (π : Equiv.Perm ι) (v : ι → M R) (hv : ∀ i, IsUnit (v i)) :
    IsUnit (blocks π v) := by
  let w := fun i => (hv (π.symm i)).unit.inv
  refine ⟨⟨blocks π v,blocks π.symm w,?_,?_⟩,rfl⟩
  · rw [blocks_mul]
    have H : (fun i => v i * w (π i)) = 1 := by
      funext i
      dsimp only [w]
      rw [π.symm_apply_apply]
      exact (hv i).unit.val_inv
    rw [H]
    exact Matrix.diagonal_one
  · have hb := blocks_mul π.symm w v
    simp only [Equiv.symm_symm] at hb
    rw [hb]
    have H : (fun i => w i * v (π.symm i)) = 1 := by
      funext i
      exact (hv (π.symm i)).unit.inv_val
    rw [H]
    exact Matrix.diagonal_one

theorem orbit_horizontal (p : ℕ) (hp : p ≠ 0) (π : Equiv.Perm ι)
    (a b a' b' c : ι → L) (h : ∀ i, Good (a i) (b i) q)
    (h' : ∀ i, Good (a' i) (b' i) (q^p)) :
    let P := blocks π (fun i => phi (a i) (b i) q (a' (π i)) (b' (π i)) (c i) p hp)
    Matrix.diagonal (fun i => transport (a i) (b i) q) * P =
      P.map (rescale q).mapMatrix * Matrix.diagonal
        (fun i => pull p hp (transport (a' i) (b' i) (q^p))) := by
  intro P
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.map_apply]
  by_cases he : π i = j
  · subst j
    simpa [P,blocks] using horizontal hp (h i) (h' (π i)) (c i)
  · simp [P,blocks,he]

theorem overlap {p : ℕ} (hp : p ≠ 0) {a' b' : L} (c : L) (h : Good a b q)
    (h' : Good a' b' (q^p)) (y y' : L) (hy : qnum p q*y = qnum p q*c+y') :
    phi a b q a' b' c p hp * pull p hp (N a' b' (q^p) * U (C y')) =
      N a b q * U (C y) * diag (C (qnum p q)) ∧
    transport a b q * (N a b q * U (C y)) =
      (rescale q).mapMatrix (N a b q * U (C y)) * U (C (q-1)) := by
  have H : K (C (qnum p q)) (C c) * U (C y') = U (C y) * diag (C (qnum p q)) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [K,U,diag,Matrix.mul_apply,Fin.sum_univ_two]
    have E := congrArg C hy
    rw [map_mul,map_add,map_mul] at E
    linear_combination -E
  have E : pull p hp (U (C y')) = U (C y') := by
    apply Matrix.ext
    intro i j
    change expand p hp (U (C y') i j) = _
    fin_cases i <;> fin_cases j <;> simp [U,expand_C]
  have E' : (rescale q).mapMatrix (U (C y)) = U (C y) := by
    apply Matrix.ext
    intro i j
    change rescale q (U (C y) i j) = _
    fin_cases i <;> fin_cases j <;> simp [U,S_const]
  constructor
  · rw [phi,map_mul,E,← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp ((invertible h').map (pull p hp))),
      Matrix.mul_assoc,H,Matrix.mul_assoc]
  · rw [logarithmic_shift h,map_mul,E',Matrix.mul_assoc]
    have e : U (C y + C (q-1)) = U (C y) * U (C (q-1)) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
    rw [e]
    rfl

end PaperProofs.IntegralFrame
