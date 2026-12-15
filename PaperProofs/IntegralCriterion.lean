import PaperProofs.RadialIntegrality
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Algebraic.Basic
open Polynomial
noncomputable section
namespace PaperProofs.Radial
variable {p : ℕ} [hp : Fact p.Prime]

def red (p : ℕ) [Fact p.Prime] := PowerSeries.map (PadicInt.toZMod (p := p))

local instance : CharP (PowerSeries (ZMod p)) p :=
  charP_of_injective_ringHom PowerSeries.C_injective p

theorem red_cyc (k : ℕ) : red p (shift p (cyclotomic (p^k) ℤ)) ≠ 0 := by
  obtain ⟨B,hB⟩ := cyclotomic.dvd_X_pow_sub_one (p^k) ℤ
  intro he
  have H := congrArg (fun F => red p (shift p F)) hB

  rw [map_mul,map_mul,he,zero_mul,map_sub,map_one,map_pow,shift,aeval_X,
    map_sub,map_pow,map_one,map_add,map_one,red,PowerSeries.map_X,add_pow_char_pow,
    one_pow,add_sub_cancel_left] at H
  exact pow_ne_zero _ PowerSeries.X_ne_zero H

theorem red_kernel {u : PowerSeries ℤ_[p]} (hu : red p u = 0) :
    (p : PowerSeries ℤ_[p]) ∣ u := by
  have h (n : ℕ) : (p : ℤ_[p]) ∣ PowerSeries.coeff n u := by
    rw [← PadicInt.norm_lt_one_iff_dvd,← PadicInt.not_isUnit_iff,
      ← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker]
    rw [← PowerSeries.coeff_map,show PowerSeries.map PadicInt.toZMod u = 0 from hu,map_zero]
  choose f hf using h
  refine ⟨PowerSeries.mk f,?_⟩
  ext n
  rw [← map_natCast (PowerSeries.C (R := ℤ_[p])),PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk,hf]

theorem no_constant {k : ℕ} (a : ℤ) (ha : a ≠ 0)
    (hd : shift p (cyclotomic (p^k) ℤ) ∣ (a : PowerSeries ℤ_[p])) : False := by
  have hn : ¬ IsUnit (shift p (cyclotomic (p^k) ℤ)) := by
    intro he
    have hz := Complex.isPrimitiveRoot_exp (p^k) (pow_ne_zero _ hp.out.ne_zero)
    apply good_den he hz
    rw [ev,cyclotomic_eq_minpoly hz (pow_pos hp.out.pos k),minpoly.aeval]
  have h : ¬ IsUnit (a : ℤ_[p]) := by
    intro hu
    apply hn
    have H := hu.map PowerSeries.C
    rw [map_intCast] at H
    exact isUnit_of_dvd_unit hd H
  rw [PadicInt.not_isUnit_iff,PadicInt.norm_int_lt_one_iff_dvd] at h
  obtain ⟨b,rfl⟩ := h
  obtain ⟨u,hu⟩ := hd
  rw [Int.cast_mul,Int.cast_natCast] at hu
  have h0 := congrArg (red p) hu
  rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,map_mul] at h0
  obtain ⟨v,rfl⟩ := red_kernel ((mul_eq_zero.mp h0.symm).resolve_left (red_cyc k))
  rw [mul_left_comm _ (p : PowerSeries ℤ_[p])] at hu
  have hpn : (p : PowerSeries ℤ_[p]) ≠ 0 := by
    intro he
    have H := congrArg PowerSeries.constantCoeff he
    rw [map_natCast,map_zero] at H
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero H
  exact no_constant b (right_ne_zero_of_mul ha)
    ⟨v,mul_left_cancel₀ hpn hu⟩
termination_by a.natAbs
decreasing_by
  subst a
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (right_ne_zero_of_mul ha)) hp.out.one_lt

theorem algebraic_value {ξ : ℂ} (hξ : IsIntegral ℤ ξ) (P : ℤ[X]) :
    IsIntegral ℤ (ev ξ P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g => rw [map_add]; exact h.add g
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,ev,map_mul,aeval_C,aeval_X_pow]
    exact (isIntegral_algebraMap).mul (hξ.pow n)

theorem forced_factor {k : ℕ} {ξ : ℂ} (hz : IsPrimitiveRoot ξ (p^k)) (P : ℤ[X])
    (hd : shift p (cyclotomic (p^k) ℤ) ∣ shift p P) :
    cyclotomic (p^k) ℤ ∣ P := by
  have hn := pow_pos hp.out.pos k
  have H (U : ℤ[X]) (h : ev ξ U = 0) : cyclotomic (p^k) ℤ ∣ U := by
    rw [cyclotomic_eq_minpoly hz hn]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h
  apply H
  by_contra he
  obtain ⟨B,hb,hB⟩ :=
    (algebraic_value (hz.isIntegral hn) P).isAlgebraic.exists_coeff_ne_zero_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero he)
  have hc : cyclotomic (p^k) ℤ ∣ B.comp P := by
    apply H
    rw [ev,aeval_comp]
    exact hB
  have h1 := map_dvd (shift p) hc
  obtain ⟨U,hU⟩ := X_dvd_sub_C (p := B)
  have h2 : P ∣ B.comp P - C (B.coeff 0) :=
    ⟨U.comp P,by simpa [sub_comp,mul_comp] using congrArg (fun Q => Q.comp P) hU⟩
  have h3 := hd.trans (map_dvd (shift p) h2)
  rw [map_sub] at h3
  have h4 := dvd_sub h1 h3
  rw [sub_sub_cancel,shift,aeval_C,eq_intCast] at h4
  exact no_constant (p := p) (k := k) _ hb h4

theorem cross {P Q A B : ℤ[X]} {f : ℂ → ℂ}
    (h : Presents P Q f) (g : Presents A B f) : P*B = A*Q := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  apply (infinite_of_mem_nhds (0:ℂ) (Metric.ball_mem_nhds _ (show (0:ℝ) < 1 by norm_num))).mono
  intro z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  simp only [Set.mem_ofPred_eq,eval_map,← aeval_def]
  change ev z (P*B) = ev z (A*Q)
  rw [map_mul,map_mul,h z hz,g z hz]
  ring

theorem integral_of_dvd {P Q : ℤ[X]} {f : ℂ → ℂ}
    (hd : Den Q) (h : Presents P Q f) (hv : shift p Q ∣ shift p P) : Integral p f := by
  induction hd generalizing P f with
  | one => exact ⟨P,1,h,by simp⟩
  | @step n Q hn _ ih =>
    rw [map_mul] at hv
    by_cases H : ∃ k : ℕ, p^k = n
    · obtain ⟨k,rfl⟩ := H
      have hz := Complex.isPrimitiveRoot_exp (p^k) hn.ne'
      obtain ⟨A,rfl⟩ := forced_factor hz P (dvd_of_mul_right_dvd hv)
      rw [map_mul] at hv
      have hne : shift p (cyclotomic (p^k) ℤ) ≠ 0 := by
        intro he
        exact red_cyc (p := p) k (by rw [he,map_zero])
      apply ih (P := A) _ ((mul_dvd_mul_iff_left hne).mp hv)
      intro z hz'
      have H' := h z hz'
      rw [map_mul,map_mul,mul_assoc] at H'
      exact mul_left_cancel₀ (inside hn hz') H'
    · have h' : Presents P Q (fun z => ev z (cyclotomic n ℤ)*f z) := by
        intro z hz
        rw [h z hz,map_mul,mul_comm _ (ev z Q),mul_assoc]
      obtain ⟨A,B,hAB,hB⟩ := ih h' (dvd_of_mul_left_dvd hv)
      refine ⟨A,B*cyclotomic n ℤ,?_,?_⟩
      · intro z hz
        rw [hAB z hz,map_mul,mul_assoc]
      · rw [map_mul]
        exact hB.mul (cyclotomic_subst_one_add_X_isUnit hn (not_exists.mp H))

theorem criterion {P Q : ℤ[X]} {f : ℂ → ℂ} (hd : Den Q) (h : Presents P Q f) :
    (shift p Q ∣ shift p P) ↔
      ∀ k : ℕ, ∀ ξ : ℂ, IsPrimitiveRoot ξ (p^k) →
        ∃ a : ℂ, Filter.Tendsto (fun r : ℝ => f (r*ξ)) (nhdsWithin 1 (Set.Iio 1)) (nhds a) := by
  constructor
  · intro hv _ _ hz
    exact finite_limit (integral_of_dvd hd h hv) hz
  intro H
  have hr : Regular p f := by
    intro k ξ hz
    obtain ⟨a,ha⟩ := H k ξ hz
    have ht := ((Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))).const_sub 1
    simpa using ht.mul ha
  obtain ⟨A,B,hAB,hB⟩ := cancel hd h hr
  have he := congrArg (shift p) (cross h hAB)
  rw [map_mul,map_mul] at he
  refine ⟨shift p A * ↑hB.unit⁻¹,?_⟩
  apply hB.mul_left_inj.mp
  rw [he]
  have hu : shift p B * ↑hB.unit⁻¹ = 1 := hB.unit.mul_inv
  calc
    _ = shift p A * shift p Q * (shift p B * ↑hB.unit⁻¹) := by rw [hu,mul_one]
    _ = _ := by ring

open PowerSeries
theorem coordinate {D : ℕ} (hc : p.Coprime D) :
    ∃ e : PowerSeries ℤ_[p] ≃ₐ[ℤ_[p]] PowerSeries ℤ_[p],
      e ((1+PowerSeries.X)^D - 1) = PowerSeries.X ∧
      PowerSeries.constantCoeff (e PowerSeries.X) = 0 ∧
      (1+e PowerSeries.X)^D = 1+PowerSeries.X := by
  let P := ((1+PowerSeries.X)^D - 1 : PowerSeries ℤ_[p])
  have hP : PowerSeries.constantCoeff P = 0 := by simp [P]
  have hu : IsUnit (PowerSeries.coeff 1 P) := by
    have H := nat_isUnit_padicInt (p := p) (u := D) (by
      intro hd
      exact hp.out.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl p) hd : p ∣ 1))
    simpa [P,coeff_one_pow] using H
  let Q := P.substInvOfIsUnit hu
  have ha := HasSubst.of_constantCoeff_zero' hP
  have hb := HasSubst.of_constantCoeff_zero' (P.constantCoeff_substInvOfIsUnit hu)
  let f : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] PowerSeries ℤ_[p] := substAlgHom hb
  let g : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] PowerSeries ℤ_[p] := substAlgHom ha
  have hfg : f.comp g = AlgHom.id _ _ := by
    apply AlgHom.ext
    intro x
    simp only [f,g,AlgHom.comp_apply,AlgHom.id_apply,coe_substAlgHom]
    rw [subst_comp_subst_apply ha hb,subst_substInvOfIsUnit_right P hP hu,X_subst]
  have hgf : g.comp f = AlgHom.id _ _ := by
    apply AlgHom.ext
    intro x
    simp only [f,g,AlgHom.comp_apply,AlgHom.id_apply,coe_substAlgHom]
    rw [subst_comp_subst_apply hb ha,subst_substInvOfIsUnit_left P hP hu,X_subst]
  have he : f P = PowerSeries.X := by
    rw [show f = substAlgHom hb from rfl,coe_substAlgHom,subst_substInvOfIsUnit_right P hP hu]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf,he,?_,?_⟩
  · change PowerSeries.constantCoeff (f PowerSeries.X) = 0
    simp only [f,coe_substAlgHom]
    rw [subst_X hb,constantCoeff_substInvOfIsUnit]
  · change (1+f PowerSeries.X)^D = _
    unfold P at he
    rw [map_sub,map_pow,map_add,map_one] at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

open Orbit

theorem integral_iff {D h t b : ℕ} (a : Block p D h t) (hd : h < D) (ht : t < D)
    (hb : 0 < b) (hbD : b < D)
    (e : PowerSeries ℤ_[p] ≃ₐ[ℤ_[p]] PowerSeries ℤ_[p]) :
    (∃ G : PowerSeries (PowerSeries ℤ_[p]), ∀ n P Q,
      Den Q → Presents P Q (R p D h b n) →
      e (shift p Q) * PowerSeries.coeff n G = e (shift p P)) ↔ b = t ∨ b = D-t := by
  constructor
  · rintro ⟨G,hG⟩
    obtain ⟨P,Q,hQ,h⟩ := R_fraction a hd hb hbD p
    have H : shift p Q ∣ shift p P := by
      refine ⟨e.symm (PowerSeries.coeff p G),e.injective ?_⟩
      rw [map_mul,AlgEquiv.apply_symm_apply,hG p P Q hQ h]
    exact necessary a hd ht hb hbD (integral_of_dvd hQ h H)
  intro hbt
  have H := (orbit_iff a hd ht hb hbD).mpr hbt
  have ha (n : ℕ) : ∃ u : PowerSeries ℤ_[p], ∀ P Q, Den Q → Presents P Q (R p D h b n) →
      e (shift p Q) * u = e (shift p P) := by
    obtain ⟨A,B,hAB,hB,u,hu,_⟩ := (H n).series
    refine ⟨e u,?_⟩
    intro P Q _ h
    rw [← map_mul]
    apply congrArg e
    have he := congrArg (shift p) (cross h hAB)
    rw [map_mul,map_mul,← hu] at he
    apply hB.mul_left_inj.mp
    rw [he]
    ring
  choose g hg using ha
  refine ⟨PowerSeries.mk g,?_⟩
  intro n
  rw [PowerSeries.coeff_mk]
  exact hg n

theorem quotient_series (a b : ℕ → ℂ) (ha : a 0 = 1) :
    PowerSeries.mk (quotient a b) * PowerSeries.mk a = PowerSeries.mk b := by
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ,Nat.sub_self,ha,mul_one,recurrence a b n]
  ring

theorem actual_Q (D h : ℕ) (z : ℂ) :
    PowerSeries.mk (fun n => Q D h n z) * PowerSeries.mk (fun n => A D h n z) =
      PowerSeries.mk (fun n => A D h n z * B D h n z) :=
  quotient_series (fun n => A D h n z) _ (by simp [A])

omit hp in
theorem four {D t : ℕ} (a : Block p D 1 t) (ht : t < D)
    (hd : D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 6) : 1 = t ∨ 1 = D-t := by
  have H := a.residue
  have h := a.ht
  rcases hd with rfl|rfl|rfl|rfl
  · omega
  · omega
  · by_cases he : t = 2
    · rw [he] at H
      unfold Nat.ModEq at H
      omega
    omega
  · have hh : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> unfold Nat.ModEq at H <;> omega

theorem four_integrality {D : ℕ} (hc : p.Coprime D)
    (hd : D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 6) :
    ∃ e : PowerSeries ℤ_[p] ≃ₐ[ℤ_[p]] PowerSeries ℤ_[p],
      (1+e PowerSeries.X)^D = 1+PowerSeries.X ∧
      PowerSeries.constantCoeff (e PowerSeries.X) = 0 ∧
      ∃ F G : PowerSeries (PowerSeries ℤ_[p]), IsUnit F ∧
        ∀ n P Q, Den Q →
          (Presents P Q (A D 1 n) → e (shift p Q) * PowerSeries.coeff n F = e (shift p P)) ∧
          (Presents P Q (R p D 1 1 n) → e (shift p Q) * PowerSeries.coeff n G = e (shift p P)) := by
  obtain ⟨e,_,h0,he⟩ := coordinate hc
  have hD : 1 < D := by omega
  obtain ⟨t,⟨a,ht⟩,_⟩ := transformed hp.out.one_lt hc Nat.one_pos hD
  obtain ⟨G,hG⟩ := (integral_iff a hD ht Nat.one_pos hD e).mpr (four a ht hd)
  obtain ⟨_,_,_,F,_,hu,hF⟩ := integral_orbit hc Nat.one_pos hD
  refine ⟨e,he,h0,PowerSeries.map e.toRingEquiv.toRingHom F,G,hu.map _,?_⟩
  intro n P Q hQ
  refine ⟨?_,hG n P Q hQ⟩
  intro h
  obtain ⟨U,V,hUV,hV,hv⟩ := (hF n).1
  rw [PowerSeries.coeff_map]
  change e (shift p Q) * e _ = _
  rw [← map_mul]
  apply congrArg e
  have hx := congrArg (shift p) (cross h hUV)
  rw [map_mul,map_mul,← hv] at hx
  apply hV.mul_left_inj.mp
  rw [hx]
  ring

def bracket {S : Type*} [CommRing S] (n : ℕ) (s : S) :=
  ∑ j ∈ Finset.range n, s^j

theorem same_ideal {D : ℕ} (hc : p.Coprime D) (u : PowerSeries ℤ_[p]) :
    bracket p ((1+PowerSeries.X : PowerSeries ℤ_[p])^D) ∣ u ↔
      shift p (cyclotomic p ℤ) ∣ u := by
  let s := (1 + PowerSeries.X : PowerSeries ℤ_[p])
  have hs : s-1 ≠ 0 := by simp [s]
  have hu (j : ℕ) : IsUnit (bracket D (s^j)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have H := nat_isUnit_padicInt (p := p) (u := D) (by
      intro hd
      exact hp.out.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl p) hd : p ∣ 1))
    simpa [s,bracket] using H
  have he : bracket p (s^D)*bracket D s = bracket p s * bracket D (s^p) := by
    apply mul_right_cancel₀ hs
    rw [mul_assoc,mul_right_comm (bracket p s),bracket,bracket,bracket,bracket,
      geom_sum_mul,geom_sum_mul,geom_sum_mul,mul_comm (s^p-1),geom_sum_mul,pow_right_comm]
  have hh : shift p (cyclotomic p ℤ) = bracket p s := by
    simp [cyclotomic_prime,shift,bracket,s]
  have hx : IsUnit (bracket D s) := by simpa using hu 1
  rw [hh]
  change bracket p (s^D) ∣ u ↔ _
  constructor
  · intro h
    have H := mul_dvd_mul_right h (bracket D s)
    rw [he] at H
    exact hx.dvd_mul_right.mp (dvd_of_mul_right_dvd H)
  · intro h
    have H := mul_dvd_mul_right h (bracket D (s^p))
    rw [← he] at H
    exact (hu p).dvd_mul_right.mp (dvd_of_mul_right_dvd H)

open Filter Topology

theorem residue {D : ℕ} (hc : p.Coprime D) {ξ : ℂ} (hz : IsPrimitiveRoot ξ p)
    {f : ℂ → ℂ} {u : PowerSeries ℤ_[p]} (he : Expands p f u) :
    bracket p ((1+PowerSeries.X : PowerSeries ℤ_[p])^D) ∣ u ↔
      Tendsto (fun r : ℝ => f (r*ξ)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨P,Q,h,hQ,hu⟩ := he
  have hz' : IsPrimitiveRoot ξ (p^1) := by simpa
  have hn := good_den hQ hz'
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hl (B : ℤ[X]) : Tendsto (fun r : ℝ => ev (r*ξ) B) (𝓝[<] 1) (𝓝 (ev ξ B)) :=
    (B.continuous_aeval.tendsto ξ).comp ht
  have H : Tendsto (fun r : ℝ => f (r*ξ)) (𝓝[<] 1) (𝓝 (ev ξ P / ev ξ Q)) := by
    apply ((hl P).div (hl Q) hn).congr'
    filter_upwards [path hp.out.pos hz,(hl Q).eventually_ne hn] with r hr hne
    rw [Pi.div_apply,h _ hr,mul_div_cancel_left₀ _ hne]
  rw [same_ideal hc]
  constructor
  · intro hd
    have H' := forced_factor hz' P (by rw [pow_one,← hu]; exact dvd_mul_of_dvd_right hd _)
    rw [pow_one,cyclotomic_eq_minpoly hz hp.out.pos] at H'
    obtain ⟨U,rfl⟩ := H'
    rw [map_mul,ev,minpoly.aeval,zero_mul,zero_div] at H
    exact H
  · intro ht'
    have hP := (div_eq_zero_iff.mp (tendsto_nhds_unique H ht')).resolve_right hn
    have hd : cyclotomic p ℤ ∣ P := by
      rw [cyclotomic_eq_minpoly hz hp.out.pos]
      exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp.out.pos) hP
    have h' := map_dvd (shift p) hd
    rw [← hu] at h'
    exact (hQ.dvd_mul_left).mp h'

theorem Expands.mul {f g : ℂ → ℂ} {u v : PowerSeries ℤ_[p]}
    (hf : Expands p f u) (hg : Expands p g v) :
    Expands p (fun z => f z * g z) (u*v) := by
  obtain ⟨A,B,h,hB,hu⟩ := hf
  obtain ⟨P,Q,k,hQ,hv⟩ := hg
  refine ⟨A*P,B*Q,?_,by rw [map_mul]; exact hB.mul hQ,?_⟩
  · intro z hz
    rw [map_mul,map_mul,h z hz,k z hz]
    ring
  · rw [map_mul,map_mul,← hu,← hv]
    ring

theorem Expands.sub {f g : ℂ → ℂ} {u v : PowerSeries ℤ_[p]}
    (hf : Expands p f u) (hg : Expands p g v) :
    Expands p (fun z => f z - g z) (u-v) := by
  obtain ⟨A,B,h,hB,hu⟩ := hf
  obtain ⟨P,Q,k,hQ,hv⟩ := hg
  refine ⟨A*Q-P*B,B*Q,?_,by rw [map_mul]; exact hB.mul hQ,?_⟩
  · intro z hz
    rw [map_sub,map_mul,map_mul,map_mul,h z hz,k z hz]
    ring
  · rw [map_mul,map_sub,map_mul,map_mul,← hu,← hv]
    ring

theorem congruence {D h t : ℕ} (a : Block p D h t) (hd : h < D) (ht : t < D)
    (k l : ℕ) (hl : l < p) {u v w : PowerSeries ℤ_[p]}
    (hu : Expands p (A D h (k*p+l)) u) (hv : Expands p (A D h l) v)
    (hw : Expands p (fun z => A D t k (z^p)) w) :
    bracket p ((1+PowerSeries.X : PowerSeries ℤ_[p])^D) ∣ u-v*w := by
  have hz := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  apply (residue a.cop hz (hu.sub (hv.mul hw))).mpr
  have L := (a.coefficients hd ht hz k l hl).1
  have L' := (a.coefficients hd ht hz 0 l hl).1
  have b : Block 1 D t t := ⟨by decide,Nat.coprime_one_left _,a.ht,ht.le,a.ht,ht.le,by rw [one_mul]⟩
  have H := (b.coefficients ht ht (show IsPrimitiveRoot (1:ℂ) 1 by simp) k 0 Nat.one_pos).1
  have hc : classical D t 0 = 1 := by simp [classical,cprod]
  have h0 : Orbit.coeff D t 0 1 1 = 1 := by simp [Orbit.coeff,Orbit.ratio]
  rw [hc,one_mul,zero_mul,zero_add] at L'
  rw [h0,mul_one,mul_one,add_zero] at H
  have T := L.sub (L'.mul (H.comp (power_limit a.hm)))
  rw [mul_comm (classical D t k),sub_self] at T
  apply T.congr
  intro r
  simp only [Function.comp_apply,coeff_eq,Complex.ofReal_pow,mul_pow,hz.pow_eq_one,mul_one]

theorem twisted_period {D t : ℕ} (hc : p.Coprime D) (ht : 0 < t) (hd : t < D) (n : ℕ) :
    ∃ w, Expands p (fun z => A D t n (z^p)) w := by
  obtain ⟨P,Q,hQ,h⟩ := Cyc.period hp.out.pos (ht.trans hd) t n
  have hr : Regular p (fun z => A D t n (z^p)) := by
    intro k ξ hz
    obtain ⟨L,hL⟩ := finite_limit (A_integral hc ht hd n) hz
    have H : ∃ a : ℂ, Tendsto (fun r : ℝ => A D t n ((r:ℂ)*ξ^p)) (𝓝[<] 1) (𝓝 a) := by
      cases k with
      | zero =>
        rw [pow_zero] at hz
        have h1 : ξ = 1 := by simpa using hz.pow_eq_one
        simpa [h1] using (show ∃ a, Tendsto (fun r : ℝ => A D t n (r*ξ))
          (𝓝[<] 1) (𝓝 a) from ⟨_,hL⟩)
      | succ k =>
        rw [pow_succ'] at hz
        have hx := hz.pow_of_dvd hp.out.ne_zero (dvd_mul_right _ _)
        rw [Nat.mul_div_cancel_left _ hp.out.pos] at hx
        exact finite_limit (A_integral hc ht hd n) hx
    obtain ⟨a,ha⟩ := H
    have hr := ((Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))).const_sub 1
    simpa [Function.comp_def,mul_pow] using hr.mul (ha.comp (power_limit hp.out.pos))
  obtain ⟨A,B,he,hB,w,hw,_⟩ := (cancel hQ h hr).series
  exact ⟨w,A,B,he,hB,hw⟩

end PaperProofs.Radial
