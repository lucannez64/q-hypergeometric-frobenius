import PaperProofs.Foreign
noncomputable section
namespace PaperProofs.Boundary
open PowerSeries Filter Topology Finset Fundamental Foreign

abbrev S := PowerSeries ℂ
abbrev Dsk := 𝓝[<] (1:ℝ)
def FiniteAt (f : ℝ → ℂ) := ∃ L, Tendsto f Dsk (𝓝 L)
def Reg (f : ℝ → S) := ∀ n : ℕ, FiniteAt (fun r => coeff n (f r))
def Mat (f : ℝ → M S) := ∀ i j, Reg (fun r => f r i j)

theorem const (a : S) : Reg (fun _ => a) := fun _ => ⟨_,tendsto_const_nhds⟩
variable {f g : ℝ → S} {A B : ℝ → M S}

theorem Reg.neg (hf : Reg f) : Reg (fun r => -f r) := by
  intro i
  obtain ⟨L,h⟩ := hf i
  exact ⟨-L,by simpa using h.neg⟩

theorem Reg.mul (hf : Reg f) (hg : Reg g) : Reg (fun r => f r*g r) := by
  intro n
  unfold Reg FiniteAt at hf hg
  choose L hL using hf
  choose K hK using hg
  simp only [coeff_mul]
  exact ⟨_,tendsto_finsetSum _ (fun i _ => (hL i.1).mul (hK i.2))⟩

theorem Mat.mul (ha : Mat A) (hb : Mat B) : Mat (fun r => A r * B r) := by
  intro i j n
  have H (k : Fin 2) := (Reg.mul (ha i k) (hb k j)) n
  unfold FiniteAt at H
  choose L hL using H
  simp only [Matrix.mul_apply,map_sum]
  exact ⟨_,tendsto_finsetSum _ (fun k _ => hL k)⟩

theorem Mat.congr (ha : Mat A) (he : A =ᶠ[Dsk] B) : Mat B := by
  intro i j n
  obtain ⟨L,h⟩ := ha i j n
  refine ⟨L,h.congr' ?_⟩
  filter_upwards [he] with r hr
  rw [hr]

theorem Reg.recover (hf : Reg f) (hg : Reg (fun r => g r * f r))
    (h0 : ∀ᶠ r in Dsk, coeff 0 (f r) = 1) : Reg g := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨L,hL⟩ := hg n
    have H (i : ℕ) (hi : i ∈ range n) : FiniteAt
        (fun r => coeff i (g r) * coeff (n-i) (f r)) := by
      obtain ⟨a,ha⟩ := ih i (mem_range.mp hi)
      obtain ⟨b,hb⟩ := hf (n-i)
      exact ⟨_,ha.mul hb⟩
    unfold FiniteAt at H
    choose! K hK using H
    refine ⟨_,(hL.sub (tendsto_finsetSum _ hK)).congr' ?_⟩
    filter_upwards [h0] with r hr
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
      Nat.sub_self,hr,mul_one]
    simp

theorem Mat.inverse (ha : Mat A) {v : S} (hv : ∀ᶠ r in Dsk, v*(A r).det = 1) :
    Mat (fun r => (A r)⁻¹) := by
  let T (r : ℝ) : M S := !![v*A r 1 1,v*(-A r 0 1);v*(-A r 1 0),v*A r 0 0]
  have hT : Mat T := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [T]
    · exact (const v).mul (ha 1 1)
    · exact ((const v).mul (ha 0 1)).neg
    · exact ((const v).mul (ha 1 0)).neg
    · exact (const v).mul (ha 0 0)
  apply hT.congr
  filter_upwards [hv] with r hr
  have he : T r * A r = 1 := by
    rw [Matrix.det_fin_two] at hr
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination hr
    · ring
    · ring
    · linear_combination hr
  exact Matrix.inv_eq_left_inv he |>.symm

variable {m D h p : ℕ} {ξ : ℂ}

theorem limit_A (hm : 0 < m) (hc : m.Coprime D) (hh : 0 < h) (hd : h < D)
    (hz : IsPrimitiveRoot ξ m) (n : ℕ) : FiniteAt (fun r => Orbit.A D h n (r*ξ)) := by
  obtain ⟨t,u,ht⟩ : ∃ t, Orbit.Block m D h t ∧ t < D := by
    by_cases H : m = 1
    · rw [H]
      exact ⟨h,⟨by decide,Nat.coprime_one_left _,hh,hd.le,hh,hd.le,by rw [one_mul]⟩,hd⟩
    exact (Orbit.transformed (by omega) hc hh hd).exists
  have H := (u.coefficients hd ht hz (n/m) (n%m) (Nat.mod_lt n hm)).1
  rw [mul_comm (_ / m) m,Nat.div_add_mod] at H
  exact ⟨_,H.congr (fun r => Orbit.coeff_eq D h n ξ r)⟩

theorem det_V (hh : 0 < h) (hd : h < D) {s : ℂ} (hs : ‖s‖ < 1) :
    (1-X)*(V D h s).det = 1 := by
  rw [V,frame,(wronskian (disk hh hd hs) _).2]
  exact (wronskian (disk hh hd hs) 0).1

theorem limit_V (hm : 0 < m) (hc : m.Coprime D) (hh : 0 < h) (hd : h < D)
    (hz : IsPrimitiveRoot ξ m) : Mat (fun r : ℝ => V D h (r*ξ)) := by
  have H : Reg (fun r : ℝ => V D h (r*ξ) 0 0) := by
    intro n
    simp_rw [(triangular D h _).2.1,(coefficients D h n _).1]
    exact limit_A hm hc hh hd hz n
  intro i j
  fin_cases i <;> fin_cases j
  · exact H
  · change Reg (fun r : ℝ => V D h (r*ξ) 0 1)
    simp_rw [(triangular D h _).1]
    exact const 0
  · intro n
    change FiniteAt (fun r : ℝ => coeff n (V D h (r*ξ) 1 0))
    simp_rw [(triangular D h _).2.2,delta,coeff_mk,(coefficients D h n _).1]
    obtain ⟨L,hL⟩ := limit_A hm hc hh hd hz n
    have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) Dsk (𝓝 ξ) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    exact ⟨_,(tendsto_finsetSum (range n) (fun j _ => (ht.pow D).pow j)).mul hL⟩
  · change Reg (fun r : ℝ => V D h (r*ξ) 1 1)
    apply H.recover
    · intro n
      refine ⟨coeff n ((1-X:S)⁻¹),tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Radial.path hm hz] with r hr
      have E := det_V hh hd hr
      rw [Matrix.det_fin_two,(triangular D h _).1,zero_mul,sub_zero,mul_comm
        (V D h _ 0 0)] at E
      have h₁ := PowerSeries.inv_mul_cancel (1-X:S) (by simp)
      have he := left_inv_eq_right_inv h₁ E
      rw [he]
    · filter_upwards with r
      rw [(triangular D h _).2.1,(coefficients D h 0 _).1]
      simp [Orbit.A]



theorem limit_pulled (hp : p.Prime) (hm : 0 < m) (hc : m.Coprime D) (hh : 0 < h)
    (hd : h < D) (hz : IsPrimitiveRoot ξ m) :
    Mat (fun r : ℝ => pull p hp.ne_zero (V D h ((r*ξ)^p))) := by
  obtain ⟨k,hk,hkD,hu⟩ : ∃ k : ℕ, 0 < k ∧ k.Coprime D ∧ IsPrimitiveRoot (ξ^p) k := by
    by_cases H : p ∣ m
    · obtain ⟨k,rfl⟩ := H
      exact ⟨k,Nat.pos_of_ne_zero (by intro h; simp [h] at hm),
        (Nat.coprime_mul_iff_left.mp hc).2,hz.pow hm rfl⟩
    exact ⟨m,hm,hc,hz.pow_of_coprime p (hp.coprime_iff_not_dvd.mpr H)⟩
  intro i j n
  change FiniteAt (fun r : ℝ => coeff n (expand p hp.ne_zero (V D h ((r*ξ)^p) i j)))
  simp only [coeff_expand]
  split_ifs
  · obtain ⟨L,hL⟩ := limit_V hk hkD hh hd hu i j (n/p)
    refine ⟨L,?_⟩
    simpa [Function.comp_def,mul_pow] using hL.comp (Radial.power_limit hp.pos)
  · exact ⟨_,tendsto_const_nhds⟩

theorem conjugated (hp : p.Prime) (hc : p.Coprime D)
    (hd : D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 6)
    (hm : 1 < m) (hmD : m.Coprime D) (hz : IsPrimitiveRoot ξ m)
    (c : ℂ → ℂ) (hcont : ContinuousAt c ξ) :
    Mat (fun r : ℝ => observed D 1 p hp.ne_zero c (r*ξ)) ↔ p ∣ m := by
  have H := criterion hp hc hd hm hmD hz c hcont
  refine ⟨fun h => H.mp (h 0 1),fun h => ?_⟩
  have hD : 1 < D := by omega
  have hh : ∀ᶠ (r : ℝ) in Dsk, observed D 1 p hp.ne_zero c (r*ξ) =
      !![1,observed D 1 p hp.ne_zero c (r*ξ) 0 1;0,C (Orbit.qnum (((r:ℂ)*ξ)^D) p)] := by
    filter_upwards [Radial.path (by omega) hz] with r hr
    rw [gauge _ Nat.one_pos hD hr]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U,K]
  refine Mat.congr ?_ (Filter.EventuallyEq.symm hh)
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  · exact const 1
  · exact H.mpr h
  · exact const 0
  · intro n
    have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) Dsk (𝓝 ξ) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    simp only [coeff_C]
    split_ifs
    · exact ⟨_,tendsto_finsetSum (range p) (fun j _ => (ht.pow D).pow j)⟩
    · exact ⟨_,tendsto_const_nhds⟩

theorem full_matrix (hp : p.Prime) (hc : p.Coprime D)
    (hd : D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 6)
    (hm : 1 < m) (hmD : m.Coprime D) (hz : IsPrimitiveRoot ξ m)
    (c : ℂ → ℂ) (hcont : ContinuousAt c ξ) :
    Mat (fun r : ℝ => frob D 1 p hp.ne_zero c (r*ξ)) ↔ p ∣ m := by
  have hD : 1 < D := by omega
  have hm' := Nat.zero_lt_of_lt hm
  have hV := limit_V hm' hmD Nat.one_pos hD hz
  have hW := limit_pulled hp hm' hmD Nat.one_pos hD hz
  rw [← conjugated hp hc hd hm hmD hz c hcont]
  constructor
  · intro H
    exact ((hV.inverse (v := 1-X) ((Radial.path hm' hz).mono
      (fun r hr => det_V Nat.one_pos hD hr))).mul H).mul hW
  intro H
  have hW' : Mat (fun r : ℝ => (pull p hp.ne_zero (V D 1 ((r*ξ)^p)))⁻¹) := by
    apply hW.inverse (v := expand p hp.ne_zero (1-X))
    filter_upwards [Radial.path hm' hz] with r hr
    have H' := det_V Nat.one_pos hD (s := ((r:ℂ)*ξ)^p) (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr hp.ne_zero)
    have E := congrArg (expand p hp.ne_zero).toRingHom H'
    rw [map_mul,map_one,RingHom.map_det] at E
    exact E
  apply ((hV.mul H).mul hW').congr
  filter_upwards [Radial.path hm' hz] with r hr
  have h₁ := V_unit Nat.one_pos hD hr
  have h₂ := (V_unit Nat.one_pos hD (s := ((r:ℂ)*ξ)^p) (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr hp.ne_zero)).map (pull p hp.ne_zero)
  rw [observed,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₁),Matrix.one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp h₂)]

end PaperProofs.Boundary
