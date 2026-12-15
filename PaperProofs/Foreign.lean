import PaperProofs.IntegralCriterion
import PaperProofs.Fundamental

noncomputable section
namespace PaperProofs.Foreign
open Filter Topology Finset Orbit Radial

variable {p m D h t : ℕ} {ξ : ℂ}

theorem scaled (pp : 0 < p) (cop : p.Coprime m) (u : Block m D h t)
    (hd : h < D) (ht : t < D) (hz : IsPrimitiveRoot ξ m) (n : ℕ) :
    Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) m * R p D h h n (r*ξ))
      (𝓝[<] 1) (𝓝 (sparse m (J D t) n - sparse (p*m) (J D t) n / p)) := by
  have hξ := hz.pow_of_coprime p cop
  have hl : Tendsto (fun r : ℝ => Orbit.qnum ((((r:ℂ)*ξ)^p)^D) m *
      sparse p (fun j => Q D h j (((r:ℂ)*ξ)^p)) n) (𝓝[<] 1) (𝓝 (sparse (p*m) (J D t) n)) := by
    by_cases hn : p ∣ n
    · have H := (Q_limit u hd ht hξ (n/p)).comp (power_limit pp)
      simpa only [sparse,hn,ite_true,Nat.dvd_div_iff_mul_dvd hn,Nat.div_div_eq_div_mul,
        Function.comp_def,Complex.ofReal_pow,mul_pow] using H
    · have hn' : ¬ p*m ∣ n := fun he => hn (dvd_trans (dvd_mul_right p m) he)
      simp [sparse,hn,hn']
  have he : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hs : Tendsto (fun r : ℝ => Orbit.qnum ((((r:ℂ)*ξ)^D)^m) p) (𝓝[<] 1) (𝓝 (p:ℂ)) := by
    have H := (he.pow D).pow m
    rw [pow_right_comm,hz.pow_eq_one,one_pow] at H
    simpa [Orbit.qnum] using tendsto_finsetSum (range p) (fun j _ => H.pow j)
  apply ((Q_limit u hd ht hz n).sub (hl.div hs (Nat.cast_ne_zero.mpr pp.ne'))).congr'
  filter_upwards [path u.hm hz] with r hr
  have hh : ‖((r:ℂ)*ξ)^D‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (u.hh.trans hd).ne'
  have hn := qnum_ne hh pp
  have hk := qnum_ne (z:=(((r:ℂ)*ξ)^D)^m) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hh u.hm.ne') pp
  have E := qnum_prod hh p m
  rw [Nat.mul_comm p m,qnum_prod hh m p,pow_right_comm _ D p] at E
  simp only [Pi.div_apply,R,mul_sub]
  congr 1
  field_simp
  linear_combination -sparse p (fun j => Q D h j (((r:ℂ)*ξ)^p)) n * E

theorem nonzero (ht : 0 < t) (hd : t < D) : J D t 1 ≠ 0 := by
  rw [J_one ht hd]
  have hD : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ht.trans hd).ne'
  intro he
  field_simp at he
  have H : (t:ℂ)^2 + ((D:ℂ)-t)^2 = 0 := by linear_combination he
  have H' : (t:ℝ)^2 + ((D:ℝ)-t)^2 = 0 := by exact_mod_cast H
  nlinarith [sq_nonneg ((D:ℝ)-t),pow_pos (show (0:ℝ) < t by positivity) 2]

def entry (p D h n : ℕ) (c : ℂ → ℂ) (z : ℂ) :=
  Orbit.qnum (z^D) p * Q D h n z - sparse p (fun j => Q D h j (z^p)) n +
    (if n = 0 then Orbit.qnum (z^D) p * c z else 0)

theorem residue (pp : 0 < p) (hm : 1 < m) (cop : p.Coprime m) (u : Block m D h t)
    (hd : h < D) (ht : t < D) (hz : IsPrimitiveRoot ξ m) (n : ℕ)
    (c : ℂ → ℂ) (hc : ContinuousAt c ξ) :
    Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) m * entry p D h n c (r*ξ))
      (𝓝[<] 1) (𝓝 (Orbit.qnum (ξ^D) p * (sparse m (J D t) n - sparse (p*m) (J D t) n / p))) := by
  have he : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hw (k : ℕ) := tendsto_finsetSum (range k) (fun j _ => (he.pow D).pow j)
  have he0 : Orbit.qnum (ξ^D) m = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ((hz.pow_of_coprime D u.cop.symm).ne_one hm))
    rw [Orbit.qnum,geom_sum_mul,zero_mul,pow_right_comm,hz.pow_eq_one,one_pow,sub_self]
  have h0 := hw m
  change Tendsto _ _ (𝓝 (Orbit.qnum (ξ^D) m)) at h0
  rw [he0] at h0
  have hh := (hw p).mul (scaled pp cop u hd ht hz n)
  have ha := h0.mul ((hw p).mul (hc.tendsto.comp he))
  rw [zero_mul] at ha
  have hj : Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) m *
      (if n = 0 then Orbit.qnum (((r:ℂ)*ξ)^D) p * c (r*ξ) else 0)) (𝓝[<] 1) (𝓝 0) := by
    split_ifs
    · exact ha
    · simp
  have H := hh.add hj
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [path u.hm hz] with r hr
  have hn := qnum_ne (z:=((r:ℂ)*ξ)^D) (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (u.hh.trans hd).ne') pp
  rw [entry,mul_add,R,← Orbit.qnum]
  congr 1
  field_simp


theorem pole (pp : 1 < p) (hm : 1 < m) (cop : p.Coprime m) (u : Block m D h t)
    (hd : h < D) (ht : t < D) (hz : IsPrimitiveRoot ξ m) (c : ℂ → ℂ) (hc : ContinuousAt c ξ) :
    Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) m * entry p D h m c (r*ξ))
      (𝓝[<] 1) (𝓝 (Orbit.qnum (ξ^D) p * J D t 1)) ∧
    ¬ ∃ L, Tendsto (fun r : ℝ => entry p D h m c (r*ξ)) (𝓝[<] 1) (𝓝 L) := by
  have hn : ¬ p*m ∣ m := by
    intro he
    exact (Nat.not_le_of_lt (by simpa using Nat.mul_lt_mul_of_pos_right pp u.hm : m < p*m))
      (Nat.le_of_dvd u.hm he)
  have H := residue (by omega) hm cop u hd ht hz m c hc
  simp only [sparse,hn,ite_false,dvd_refl,ite_true,Nat.div_self u.hm,zero_div,sub_zero] at H
  refine ⟨H,?_⟩
  rintro ⟨L,hL⟩
  have he : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hw := tendsto_finsetSum (range m) (fun j _ => (he.pow D).pow j)
  have hz' := hz.pow_of_coprime D u.cop.symm
  have H0 : Orbit.qnum (ξ^D) m = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hz'.ne_one hm))
    rw [Orbit.qnum,geom_sum_mul,zero_mul,hz'.pow_eq_one,sub_self]
  change Tendsto _ _ (𝓝 (Orbit.qnum (ξ^D) m)) at hw
  rw [H0] at hw
  have heq := tendsto_nhds_unique H (hw.mul hL)
  rw [zero_mul] at heq
  have hp : Orbit.qnum (ξ^D) p ≠ 0 := by
    intro he'
    apply (hz'.pow_of_coprime p cop).ne_one hm
    exact sub_eq_zero.mp (by rw [← geom_sum_mul,← Orbit.qnum,he',zero_mul])
  exact mul_ne_zero hp (nonzero u.ht ht) heq

open PowerSeries Fundamental

def ratioSeries (D h : ℕ) (s : ℂ) := mk (fun i => Q D h i s)
def frame (D h : ℕ) (s : ℂ) := N (s^h) (s^(D-h)) (s^D)
def V (D h : ℕ) (s : ℂ) := frame D h s * U (-ratioSeries D h s)

theorem triangular (D h : ℕ) (s : ℂ) :
    V D h s 0 1 = 0 ∧ V D h s 0 0 = F (s^h) (s^(D-h)) (s^D) ∧
    V D h s 1 0 = delta (s^D) (F (s^h) (s^(D-h)) (s^D)) := by
  have E : F (s^h) (s^(D-h)) (s^D) = mk (fun i => A D h i s) := by
    ext i
    rw [coeff_mk]
    exact (coefficients D h i s).1
  have H : G (s^h) (s^(D-h)) (s^D) = mk (fun i => A D h i s * B D h i s) := by
    ext i
    rw [coeff_mk]
    exact (coefficients D h i s).2
  simp [V,frame,N,U,Matrix.mul_apply,Fin.sum_univ_two,H,E,ratioSeries,
    mul_comm (mk (fun i => A D h i s)),actual_Q]

theorem V_unit (hh : 0 < h) (hd : h < D) {s : ℂ} (hs : ‖s‖ < 1) :
    IsUnit (V D h s) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [V,frame,(wronskian (disk hh hd hs) _).2]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (invertible (disk hh hd hs))

def frob (D h p : ℕ) (hp : p ≠ 0) (c : ℂ → ℂ) (s : ℂ) :=
  phi (s^h) (s^(D-h)) (s^D) ((s^p)^h) ((s^p)^(D-h)) (c s) p hp

def observed (D h p : ℕ) (hp : p ≠ 0) (c : ℂ → ℂ) (s : ℂ) :=
  (V D h s)⁻¹ * frob D h p hp c s * pull p hp (V D h (s^p))

theorem gauge (hp : p ≠ 0) (hh : 0 < h) (hd : h < D) {s : ℂ} (hs : ‖s‖ < 1)
    (c : ℂ → ℂ) :
    observed D h p hp c s =
      U (ratioSeries D h s) * PaperProofs.K (C (Orbit.qnum (s^D) p)) (C (c s)) *
        U (-expand p hp (ratioSeries D h (s^p))) := by
  have h₀ := (Matrix.isUnit_iff_isUnit_det _).mp (V_unit hh hd hs)
  have he : V D h s * U (ratioSeries D h s) = frame D h s := by
    rw [V,Matrix.mul_assoc,show U (-ratioSeries D h s) * U (ratioSeries D h s) = 1 by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two]]
    simp
  have ha : (V D h s)⁻¹ * frame D h s = U (ratioSeries D h s) := by
    rw [← he,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h₀,Matrix.one_mul]
  have hb : IsUnit (pull p hp (frame D h (s^p))) :=
    (invertible (disk hh hd (show ‖s^p‖ < 1 by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hp))).map _
  have hx : pull p hp (U (-ratioSeries D h (s^p))) =
      U (-expand p hp (ratioSeries D h (s^p))) := by
    apply Matrix.ext
    intro i j
    change expand p hp (U (-ratioSeries D h (s^p)) i j) = _
    fin_cases i <;> fin_cases j <;> simp [U]
  rw [observed,frob,phi,pow_right_comm s D p]
  change (V D h s)⁻¹ * (frame D h s * PaperProofs.K (C (Orbit.qnum (s^D) p)) (C (c s)) *
    (pull p hp (frame D h (s^p)))⁻¹) * pull p hp (frame D h (s^p) * _) = _
  rw [map_mul,hx,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,ha,
    Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hb)]

theorem observed_coeff (hp : p ≠ 0) (hh : 0 < h) (hd : h < D) {s : ℂ} (hs : ‖s‖ < 1)
    (c : ℂ → ℂ) (n : ℕ) : PowerSeries.coeff n (observed D h p hp c s 0 1) =
      entry p D h n c s := by
  rw [gauge hp hh hd hs]
  simp [U,PaperProofs.K,Matrix.mul_apply,Fin.sum_univ_two,ratioSeries,entry,
    coeff_mul_C,coeff_expand,coeff_C,sparse,-map_mul,← map_mul C]
  ring

theorem matrix_pole (pp : 1 < p) (hm : 1 < m) (cop : p.Coprime m) (u : Block m D h t)
    (hd : h < D) (ht : t < D) (hz : IsPrimitiveRoot ξ m) (c : ℂ → ℂ) (hc : ContinuousAt c ξ) :
    let hp : p ≠ 0 := by omega
    let f := fun (n : ℕ) (r : ℝ) => PowerSeries.coeff n (observed D h p hp c (r*ξ) 0 1)
    (∀ n, Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) m * f n r)
      (𝓝[<] 1) (𝓝 (Orbit.qnum (ξ^D) p * (sparse m (J D t) n - sparse (p*m) (J D t) n / p)))) ∧
    ¬ ∃ L, Tendsto (f m) (𝓝[<] 1) (𝓝 L) := by
  dsimp only
  constructor
  · intro n
    apply (residue (by omega) hm cop u hd ht hz n c hc).congr'
    filter_upwards [path u.hm hz] with r hr
    rw [observed_coeff _ u.hh hd hr]
  · rintro ⟨L,hL⟩
    refine (pole pp hm cop u hd ht hz c hc).2 ⟨L,hL.congr' ?_⟩
    filter_upwards [path u.hm hz] with r hr
    rw [observed_coeff _ u.hh hd hr]

section
open Polynomial
theorem removable {f : ℂ → ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot ξ m) (hf : Cyc f)
    (ha : Tendsto (fun r : ℝ => (1-(r:ℂ)) * f (r*ξ)) (𝓝[<] 1) (𝓝 0)) :
    ∃ P Q : ℤ[X], Presents P Q f ∧ ev ξ Q ≠ 0 := by
  obtain ⟨P,Q,hd,h⟩ := hf
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hl (B : ℤ[X]) : Tendsto (fun r : ℝ => ev (r*ξ) B) (𝓝[<] 1) (𝓝 (ev ξ B)) :=
    (B.continuous_aeval.tendsto ξ).comp ht
  induction hd generalizing f P with
  | one => exact ⟨_,_,h,by simp⟩
  | @step n Q hn _ ih =>
    let T := cyclotomic n ℤ
    by_cases H : ev ξ T = 0
    · have hξ : IsPrimitiveRoot ξ n := by
        apply (isRoot_cyclotomic_iff_charZero hn).mp
        rw [Polynomial.IsRoot,← map_cyclotomic n (algebraMap ℤ ℂ),eval_map]
        exact H
      have hv : ev ξ P = 0 := by
        have E (z : ℂ) : ev z T = (T.map (algebraMap ℤ ℂ)).eval z := by
          rw [ev,aeval_def,eval_map]
        obtain ⟨U,hU⟩ := (dvd_iff_isRoot.mpr (show IsRoot (T.map (algebraMap ℤ ℂ)) ξ
          from (E ξ).symm.trans H))
        have hu := (((U.continuous_aeval.tendsto ξ).comp ht).mul (hl Q)).mul ha
        have HH := hu.const_mul (-ξ)
        rw [mul_zero,mul_zero] at HH
        apply tendsto_nhds_unique (hl P)
        apply HH.congr'
        filter_upwards [path hm hz] with r hr
        rw [h _ hr,map_mul]
        change _ = ev _ T * _ * _
        simp only [Function.comp_apply,E,hU,eval_mul,eval_sub,eval_X,eval_C,coe_aeval_eq_eval]
        ring
      have hdvd : cyclotomic n ℤ ∣ P := by
        rw [cyclotomic_eq_minpoly hξ hn]
        exact minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hn) hv
      obtain ⟨A,rfl⟩ := hdvd
      refine ih (P := A) ha ?_
      intro z hz'
      have hh := h z hz'
      rw [map_mul,map_mul,mul_assoc] at hh
      exact mul_left_cancel₀ (inside hn hz') hh
    · let g := fun z => ev z T * f z
      have hg := (hl T).mul ha
      rw [mul_zero] at hg
      have hg' : Tendsto (fun r : ℝ => (1-(r:ℂ)) * g (r*ξ)) (𝓝[<] 1) (𝓝 0) :=
        hg.congr (fun r => mul_left_comm _ _ _)
      have h' : Presents P Q g := by
        intro z hz'
        rw [h z hz',map_mul,mul_comm _ (ev z Q),mul_assoc]
      obtain ⟨A,B,hAB,hB⟩ := ih hg' P h'
      refine ⟨A,B*T,?_,by rw [map_mul]; exact mul_ne_zero hB H⟩
      intro z hz'
      rw [hAB z hz',map_mul,mul_assoc]
end

theorem native {b : ℕ} (a : Block p D h b) (hd : h < D) (hb : b < D)
    (hm : 0 < m) (hc : m.Coprime D) (hz : IsPrimitiveRoot ξ (p*m)) (n : ℕ) :
    ∃ P Q : Polynomial ℤ, Presents P Q (R p D h b n) ∧ ev ξ Q ≠ 0 := by
  obtain ⟨t,u,htD⟩ : ∃ t, Block m D b t ∧ t < D := by
    by_cases H : m = 1
    · rw [H]
      exact ⟨b,⟨by decide,Nat.coprime_one_left _,a.ht,hb.le,a.ht,hb.le,by rw [one_mul]⟩,hb⟩
    exact (transformed (by omega) hc a.ht hb).exists
  have w : Block (p*m) D h t :=
    ⟨Nat.mul_pos a.hm hm,a.cop.mul_left u.cop,a.hh,hd.le,u.ht,htD.le,by
      rw [mul_assoc]; exact (u.residue.mul_left p).trans a.residue⟩
  apply removable w.hm hz (R_fraction a hd a.ht hb n)
  have ht := ((Complex.continuous_ofReal.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1)))
  have ht' := ht.mul_const ξ
  let N := D*(p*m)
  have hN := Nat.mul_pos (a.hh.trans hd) w.hm
  have hsum : Tendsto (fun r : ℝ => Orbit.qnum (r:ℂ) N) (𝓝[<] 1) (𝓝 (N:ℂ)) := by
    simpa [Orbit.qnum] using tendsto_finsetSum (range N) (fun j _ => ht.pow j)
  have H := ((R_limit a.hm w u hd hb htD hz n).mul ((ht'.pow D).const_sub 1)).div
    hsum (Nat.cast_ne_zero.mpr hN.ne')
  rw [zero_mul,zero_div] at H
  apply H.congr'
  filter_upwards [path w.hm hz] with r hr
  have hn := qnum_ne (n := N) (z := (r:ℂ))
    (by rw [norm_mul,hz.norm'_eq_one w.hm.ne',mul_one] at hr; exact hr) hN
  have he : Orbit.qnum (((r:ℂ)*ξ)^D) (p*m) * (1-((r:ℂ)*ξ)^D) =
      Orbit.qnum (r:ℂ) N * (1-(r:ℂ)) := by
    rw [Orbit.qnum,Orbit.qnum,← neg_sub _ 1,← neg_sub (r:ℂ) 1,mul_neg,mul_neg,
      geom_sum_mul,geom_sum_mul,← pow_mul,mul_pow,show ξ^(D*(p*m)) = 1 by
        rw [pow_mul',hz.pow_eq_one,one_pow],mul_one]
  rw [Pi.div_apply,mul_right_comm,he]
  field_simp

theorem criterion (hp : p.Prime) (hc : p.Coprime D)
    (hd : D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 6)
    (hm : 1 < m) (hmD : m.Coprime D) (hz : IsPrimitiveRoot ξ m)
    (c : ℂ → ℂ) (hcont : ContinuousAt c ξ) :
    (∀ n, ∃ L, Tendsto (fun r : ℝ => PowerSeries.coeff n
      (observed D 1 p hp.ne_zero c (r*ξ) 0 1)) (𝓝[<] 1) (𝓝 L)) ↔ p ∣ m := by
  have hD : 1 < D := by omega
  constructor
  · intro H
    by_contra hn
    obtain ⟨t,⟨u,ht⟩,_⟩ := transformed hm hmD Nat.one_pos hD
    exact (matrix_pole hp.one_lt hm (hp.coprime_iff_not_dvd.mpr hn)
      u hD ht hz c hcont).2 (H m)
  rintro ⟨k,rfl⟩ n
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
  obtain ⟨b,⟨a,hb⟩,_⟩ := transformed hp.one_lt hc Nat.one_pos hD
  obtain ⟨P,Q',hPQ,hQ⟩ := native a hD hb hk ((Nat.coprime_mul_iff_left.mp hmD).2) hz n
  have E : R p D 1 b n = R p D 1 1 n := by
    rcases four a hb hd with e|e
    · rw [← e]
    · have h : b = D-1 := by omega
      rw [h]
      funext s
      unfold R
      simp_rw [complement_Q hD]
  rw [E] at hPQ
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hl (B : Polynomial ℤ) : Tendsto (fun r : ℝ => ev (r*ξ) B) (𝓝[<] 1) (𝓝 (ev ξ B)) :=
    (B.continuous_aeval.tendsto ξ).comp ht
  have hw := tendsto_finsetSum (range p) (fun j _ => (ht.pow D).pow j)
  have H := (hw.mul ((hl P).div (hl Q') hQ)).add
    ((hw.mul (hcont.tendsto.comp ht)).mul_const (if n = 0 then (1:ℂ) else 0))
  refine ⟨_,H.congr' ?_⟩
  filter_upwards [path (by omega) hz,(hl Q').eventually_ne hQ] with r hr hne
  have hn := qnum_ne (z:=((r:ℂ)*ξ)^D) (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (by omega)) hp.pos
  rw [observed_coeff _ Nat.one_pos hD hr,entry,Pi.div_apply,hPQ _ hr,
    mul_div_cancel_left₀ _ hne,R,← Orbit.qnum]
  simp only [Function.comp_apply]
  split_ifs <;> field_simp
  ring

end PaperProofs.Foreign
