import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace PaperProofs

open Polynomial PowerSeries

section CyclotomicUnits

/-- A natural number not divisible by `p` is a unit in `ℤ_[p]`. -/
lemma nat_isUnit_padicInt {p : ℕ} [hp : Fact p.Prime] {u : ℕ} (hndvd : ¬ p ∣ u) :
    IsUnit (u : ℤ_[p]) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast]
  intro hz
  exact hndvd ((ZMod.natCast_eq_zero_iff u p).mp hz)

/-- If `m ≥ 1` is not a power of the prime `p`, then `Φ_m(1)` is a unit in `ℤ_[p]`. -/
theorem cyclotomic_eval_one_isUnit_padicInt {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (_hm : 1 ≤ m) (hnp : ∀ k : ℕ, p ^ k ≠ m) :
    IsUnit (((cyclotomic m ℤ).eval 1 : ℤ) : ℤ_[p]) := by
  by_cases hpp : ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, q ^ k = m
  · rcases hpp with ⟨q, hq, k, rfl⟩
    have : Fact q.Prime := ⟨hq⟩
    cases k with
    | zero =>
      exact (hnp 0 (by simp)).elim
    | succ k =>
      have hqp : q ≠ p := by
        intro heq
        subst heq
        exact hnp (k + 1) rfl
      rw [eval_one_cyclotomic_prime_pow]
      have hndvd : ¬ p ∣ q := fun hd =>
        hqp (((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd).symm)
      simpa using nat_isUnit_padicInt (p := p) hndvd
  · have hnot : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ m := fun hq k heq =>
      hpp ⟨_, hq, k, heq⟩
    rw [eval_one_cyclotomic_not_prime_pow hnot]
    simp

/-- Because `Φ_m(X) ∈ ℤ[X]` is monic, divisibility by `Φ_m(X)` in `ℚ[X]` implies
divisibility in `ℤ[X]`. -/
theorem cyclotomic_monic_dvd_int (m : ℕ) (P : ℤ[X])
    (hdvd : cyclotomic m ℚ ∣ P.map (Int.castRingHom ℚ)) :
    cyclotomic m ℤ ∣ P := by
  have hmon : (cyclotomic m ℤ).Monic := cyclotomic.monic m ℤ
  have hdecomp : P %ₘ cyclotomic m ℤ + cyclotomic m ℤ * (P /ₘ cyclotomic m ℤ) = P :=
    modByMonic_add_div P (cyclotomic m ℤ)
  have hmap_cyc : (cyclotomic m ℤ).map (Int.castRingHom ℚ) = cyclotomic m ℚ := by
    simp [map_cyclotomic]
  have hmod_dvd : cyclotomic m ℚ ∣ (P %ₘ cyclotomic m ℤ).map (Int.castRingHom ℚ) := by
    have hP : (P %ₘ cyclotomic m ℤ).map (Int.castRingHom ℚ) =
        P.map (Int.castRingHom ℚ) - cyclotomic m ℚ * (P /ₘ cyclotomic m ℤ).map (Int.castRingHom ℚ) := by
      have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdecomp
      simp only [Polynomial.map_add, Polynomial.map_mul, hmap_cyc] at h1
      linear_combination h1
    rw [hP]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hmod_zero : P %ₘ cyclotomic m ℤ = 0 := by
    by_contra hne
    have hlt : (P %ₘ cyclotomic m ℤ).degree < (cyclotomic m ℤ).degree :=
      degree_modByMonic_lt P hmon
    have hmap_ne : (P %ₘ cyclotomic m ℤ).map (Int.castRingHom ℚ) ≠ 0 := by
      intro hz
      apply hne
      exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hz)
    have hle : (cyclotomic m ℚ).degree ≤ ((P %ₘ cyclotomic m ℤ).map (Int.castRingHom ℚ)).degree :=
      Polynomial.degree_le_of_dvd hmod_dvd hmap_ne
    have hdeg1 : ((P %ₘ cyclotomic m ℤ).map (Int.castRingHom ℚ)).degree =
        (P %ₘ cyclotomic m ℤ).degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective _
    have hdeg2 : (cyclotomic m ℚ).degree = (cyclotomic m ℤ).degree := by
      rw [← hmap_cyc, Polynomial.degree_map_eq_of_injective Int.cast_injective]
    rw [hdeg1, hdeg2] at hle
    exact not_lt_of_ge hle hlt
  rw [hmod_zero, zero_add] at hdecomp
  exact ⟨P /ₘ cyclotomic m ℤ, hdecomp.symm⟩

/-- Substituting `s = 1 + v` into `Φ_m(s)` yields a unit in `ℤ_p[[v]]` whenever `m ≥ 1`
is not a power of `p`. -/
theorem cyclotomic_subst_one_add_X_isUnit {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) (hnp : ∀ k : ℕ, p ^ k ≠ m) :
    IsUnit (Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ_[p]) (cyclotomic m ℤ)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have heval : PowerSeries.constantCoeff
      (Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ_[p]) (cyclotomic m ℤ)) =
      (((cyclotomic m ℤ).eval 1 : ℤ) : ℤ_[p]) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    have h1 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℤ_[p]) = 1 := by simp
    have h2 : (PowerSeries.constantCoeff (R := ℤ_[p])).comp (algebraMap ℤ (PowerSeries ℤ_[p])) =
        Int.castRingHom ℤ_[p] := RingHom.ext_int _ _
    rw [h1, h2, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
      Polynomial.sum_def, Polynomial.sum_def]
    simp
  rw [heval]
  exact cyclotomic_eval_one_isUnit_padicInt hm hnp

/-- Any finite product of non-`p`-power cyclotomic polynomials becomes a unit in `ℤ_p[[v]]`
under `s = 1 + v`. -/
theorem cyclotomic_prod_subst_isUnit {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (hm : ∀ i ∈ s, 1 ≤ m i) (hnp : ∀ i ∈ s, ∀ k : ℕ, p ^ k ≠ m i) :
    IsUnit (∏ i ∈ s, Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ_[p]) (cyclotomic (m i) ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (cyclotomic_subst_one_add_X_isUnit
      (hm a (Finset.mem_insert_self a s)) (hnp a (Finset.mem_insert_self a s))).mul
      (ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
          (fun i hi => hnp i (Finset.mem_insert_of_mem hi)))

end CyclotomicUnits

section DieudonneDwork

/-- For every prime `p` (including `p = 2`) and every `k ≥ 1`, `v_p(k!) + 1 ≤ k`,
so `p^k / k! ∈ p ℤ_p`. -/
theorem padic_exp_term_div_p {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℤ_[p], ((p : ℚ_[p]) ^ k / (k.factorial : ℚ_[p])) = (p : ℚ_[p]) * (r : ℚ_[p]) := by
  have hkne : k ≠ 0 := by omega
  have hlt : multiplicity p k.factorial < k :=
    multiplicity_factorial_lt_of_ne_zero p hkne
  have hfact_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  set v := multiplicity p k.factorial
  have hdvd : p ^ v ∣ k.factorial := pow_multiplicity_dvd p k.factorial
  rcases hdvd with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact hfact_ne hu
  have hndvd : ¬ p ∣ u := by
    intro hpu
    have hpow : p ^ (v + 1) ∣ k.factorial := by
      rcases hpu with ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      rw [hu, pow_succ]
      ring
    have hle : v + 1 ≤ multiplicity p k.factorial :=
      (multiplicity_dvd_iff_le hfact_ne).mp hpow
    omega
  have hu_unit : IsUnit (u : ℤ_[p]) := nat_isUnit_padicInt hndvd
  rcases hu_unit with ⟨uU, huU⟩
  refine ⟨(p : ℤ_[p]) ^ (k - 1 - v) * (uU⁻¹ : ℤ_[p]ˣ), ?_⟩
  have hk_eq : k = 1 + (k - 1 - v) + v := by omega
  have hfact_cast : (k.factorial : ℚ_[p]) = (p : ℚ_[p]) ^ v * (u : ℚ_[p]) := by
    exact_mod_cast hu
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu_qne : (u : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hu_ne
  have hinv : ((uU⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) = (u : ℚ_[p])⁻¹ := by
    have h1 : ((uU : ℤ_[p]) : ℚ_[p]) * ((uU⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) = 1 := by
      change algebraMap ℤ_[p] ℚ_[p] (uU : ℤ_[p]) * algebraMap ℤ_[p] ℚ_[p] (uU⁻¹ : ℤ_[p]ˣ) = 1
      rw [← map_mul, Units.mul_inv, map_one]
    have huU' : ((uU : ℤ_[p]) : ℚ_[p]) = (u : ℚ_[p]) := by
      rw [huU]; simp
    rw [huU'] at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [hfact_cast, div_eq_mul_inv, mul_inv]
  push_cast
  rw [hinv]
  conv_lhs => rw [hk_eq, pow_add, pow_add, pow_one]
  field_simp

/-- Frobenius congruence in `ℤ_p[X]`: for any polynomial `P ∈ ℤ_p[X]` and any `n`,
`(P^p).coeff n` is congruent modulo `p` to `P.coeff (n/p)` (if `p ∣ n`) or `0` (if `p ∤ n`). -/
theorem poly_pow_p_coeff_mod_p {p : ℕ} [hp : Fact p.Prime] (P : Polynomial ℤ_[p]) (n : ℕ) :
    ∃ d : ℤ_[p],
      (P ^ p).coeff n - (if p ∣ n then P.coeff (n / p) else 0) = (p : ℤ_[p]) * d := by
  let π : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hker : ∀ x : ℤ_[p], π x = 0 → ∃ d : ℤ_[p], x = (p : ℤ_[p]) * d := by
    intro x hx
    have hmem : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]
      exact hx
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    exact hmem
  apply hker
  rw [map_sub]
  have hmap_pow : (P ^ p).map π = (P.map π) ^ p := by simp [Polynomial.map_pow]
  have h1 : π ((P ^ p).coeff n) = ((P.map π) ^ p).coeff n := by
    rw [← Polynomial.coeff_map, hmap_pow]
  have hpow_expand : (P.map π) ^ p = Polynomial.expand (ZMod p) p (P.map π) := by
    have hfrob : Polynomial.map (frobenius (ZMod p) p) (Polynomial.expand (ZMod p) p (P.map π)) =
        (P.map π) ^ p := Polynomial.map_frobenius_expand p (P.map π)
    have hid : ∀ f : Polynomial (ZMod p), Polynomial.map (frobenius (ZMod p) p) f = f := by
      intro f
      ext k
      simp
    rw [← hfrob, hid]
  rw [h1, hpow_expand, Polynomial.coeff_expand hp.out.pos]
  split_ifs with hdvd
  · simp [Polynomial.coeff_map]
  · simp

/-- Complete Dieudonné–Dwork integrality lemma over `ℚ_p[[X]]` (for every prime `p`,
including `p = 2`): if `S(0) = 1` and `S(X)^p = S(X^p) · (1 + p H(X))` where `H ∈ ℤ_p[[X]]`
has `H(0) = 0`, then every coefficient of `S` lies in `ℤ_p`. -/
theorem dieudonne_dwork_integrality {p : ℕ} [hp : Fact p.Prime]
    (S Sf : PowerSeries ℚ_[p]) (H : PowerSeries ℤ_[p])
    (hS0 : PowerSeries.coeff 0 S = 1)
    (hSf : ∀ n, PowerSeries.coeff n Sf = if p ∣ n then PowerSeries.coeff (n / p) S else 0)
    (hH0 : PowerSeries.coeff 0 H = 0)
    (heq : S ^ p = Sf * (1 + (p : PowerSeries ℚ_[p]) * H.map (algebraMap ℤ_[p] ℚ_[p]))) :
    ∀ n, ∃ a : ℤ_[p], PowerSeries.coeff n S = (a : ℚ_[p]) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · exact ⟨1, by simp [hS0]⟩
    set n := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    choose a ha using fun (k : ℕ) (hk : k < n) => ih k hk
    let P : Polynomial ℤ_[p] := ∑ k ∈ Finset.range n,
      if hk : k < n then Polynomial.C (a k hk) * Polynomial.X ^ k else 0
    have hP_coeff : ∀ (k : ℕ) (hk : k < n), P.coeff k = a k hk := by
      intro k hk
      change (Polynomial.lcoeff ℤ_[p] k) P = a k hk
      simp only [P, map_sum]
      rw [Finset.sum_eq_single k]
      · simp [hk, Polynomial.lcoeff_apply]
      · intro j hj hjk
        by_cases hjn : j < n
        · simp [hjn, Polynomial.lcoeff_apply, Ne.symm hjk]
        · simp [hjn]
      · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
    have hP_coeff_ge : ∀ k ≥ n, P.coeff k = 0 := by
      intro k hk
      change (Polynomial.lcoeff ℤ_[p] k) P = 0
      simp only [P, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hjk : k ≠ j := by omega
      simp [hjn, Polynomial.lcoeff_apply, hjk]
    let PQ : PowerSeries ℚ_[p] := (P.map (algebraMap ℤ_[p] ℚ_[p]) : PowerSeries ℚ_[p])
    have hPQ_coeff : ∀ k, PowerSeries.coeff k PQ = ((P.coeff k : ℤ_[p]) : ℚ_[p]) := by
      intro k
      simp [PQ, Polynomial.coeff_coe]
    let R : PowerSeries ℚ_[p] := S - PQ
    have hR_lt : ∀ k < n, PowerSeries.coeff k R = 0 := by
      intro k hk
      simp [R, hPQ_coeff, hP_coeff k hk, ha k hk]
    have hR_n : PowerSeries.coeff n R = PowerSeries.coeff n S := by
      simp [R, hPQ_coeff, hP_coeff_ge n le_rfl]
    have hPQ0 : PowerSeries.coeff 0 PQ = 1 := by
      rw [hPQ_coeff, hP_coeff 0 hn_pos]
      have := ha 0 hn_pos
      rw [hS0] at this
      exact this.symm
    have hS_split : S = PQ + R := by ring
    have hSp_coeff : PowerSeries.coeff n (S ^ p) =
        ((P ^ p).coeff n : ℚ_[p]) + (p : ℚ_[p]) * PowerSeries.coeff n S := by
      rw [hS_split, add_pow, map_sum]
      have hsum_split : ∑ j ∈ Finset.range (p + 1),
          PowerSeries.coeff n (PQ ^ j * R ^ (p - j) * ((p.choose j : ℕ) : PowerSeries ℚ_[p])) =
          PowerSeries.coeff n (PQ ^ p * R ^ 0 * ((p.choose p : ℕ) : PowerSeries ℚ_[p])) +
          PowerSeries.coeff n (PQ ^ (p - 1) * R ^ 1 * ((p.choose (p - 1) : ℕ) : PowerSeries ℚ_[p])) := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have hzero : ∀ j ∈ Finset.range (p + 1), j ≠ p → j ≠ p - 1 →
            PowerSeries.coeff n (PQ ^ j * R ^ (p - j) * ((p.choose j : ℕ) : PowerSeries ℚ_[p])) = 0 := by
          intro j hj hjp hjp1
          have hmem : j < p + 1 := Finset.mem_range.mp hj
          have hge2 : 2 ≤ p - j := by omega
          have hRpow : ∀ k ≤ n, PowerSeries.coeff k (R ^ (p - j)) = 0 := by
            intro k hk
            have hR2 : R ^ (p - j) = R * R * R ^ (p - j - 2) := by
              rw [← pow_two, ← pow_add, Nat.add_sub_cancel' hge2]
            rw [hR2, mul_assoc, PowerSeries.coeff_mul]
            apply Finset.sum_eq_zero
            intro x hx
            rw [Finset.mem_antidiagonal] at hx
            by_cases hx1 : x.1 < n
            · rw [hR_lt x.1 hx1, zero_mul]
            · have hx2 : x.2 < n := by omega
              rw [PowerSeries.coeff_mul]
              have hinner : ∑ y ∈ Finset.antidiagonal x.2,
                  PowerSeries.coeff y.1 R * PowerSeries.coeff y.2 (R ^ (p - j - 2)) = 0 := by
                apply Finset.sum_eq_zero
                intro y hy
                rw [Finset.mem_antidiagonal] at hy
                rw [hR_lt y.1 (by omega), zero_mul]
              rw [hinner, mul_zero]
          rw [mul_right_comm, PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_antidiagonal] at hx
          rw [hRpow x.2 (by omega), mul_zero]
        have hp_mem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
        have hp1_mem : p - 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
        have hne : p ≠ p - 1 := by omega
        rw [← Finset.add_sum_erase _ _ hp_mem]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hp1_mem⟩)]
        have hrest : ∑ x ∈ ((Finset.range (p + 1)).erase p).erase (p - 1),
            PowerSeries.coeff n (PQ ^ x * R ^ (p - x) * ((p.choose x : ℕ) : PowerSeries ℚ_[p])) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have h1 := Finset.mem_erase.mp hj
          have h2 := Finset.mem_erase.mp h1.2
          exact hzero j h2.2 h2.1 h1.1
        rw [hrest, add_zero, Nat.sub_self, show p - (p - 1) = 1 by omega]
      rw [hsum_split]
      have hterm0 : PowerSeries.coeff n (PQ ^ p * R ^ 0 * ((p.choose p : ℕ) : PowerSeries ℚ_[p])) = ((P ^ p).coeff n : ℚ_[p]) := by
        simp only [pow_zero, mul_one, Nat.choose_self, Nat.cast_one, PQ]
        have hpow_coe : ((P.map (algebraMap ℤ_[p] ℚ_[p]) : PowerSeries ℚ_[p]) ^ p) =
            (((P ^ p).map (algebraMap ℤ_[p] ℚ_[p])) : PowerSeries ℚ_[p]) := by
          rw [Polynomial.map_pow, Polynomial.coe_pow]
        rw [hpow_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
        rfl
      have hterm1 : PowerSeries.coeff n (PQ ^ (p - 1) * R ^ 1 * ((p.choose (p - 1) : ℕ) : PowerSeries ℚ_[p])) =
          (p : ℚ_[p]) * PowerSeries.coeff n S := by
        have hch : p.choose (p - 1) = p := by
          rw [Nat.choose_symm (by have := hp.out.pos; omega), Nat.choose_one_right]
        rw [pow_one, hch, mul_comm _ (p : PowerSeries ℚ_[p]), ← mul_assoc]
        have hcoeff_nat : PowerSeries.coeff n ((p : PowerSeries ℚ_[p]) * PQ ^ (p - 1) * R) =
            (p : ℚ_[p]) * PowerSeries.coeff n (PQ ^ (p - 1) * R) := by
          rw [mul_assoc, show (p : PowerSeries ℚ_[p]) = PowerSeries.C (p : ℚ_[p]) by simp,
            PowerSeries.coeff_C_mul]
        rw [hcoeff_nat, PowerSeries.coeff_mul]
        rw [Finset.sum_eq_single (0, n)]
        · have hPQp0 : PowerSeries.coeff 0 (PQ ^ (p - 1)) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
              ← PowerSeries.coeff_zero_eq_constantCoeff, hPQ0, one_pow]
          rw [hPQp0, one_mul, hR_n]
        · intro x hx hxne
          rw [Finset.mem_antidiagonal] at hx
          have hx2 : x.2 < n := by
            by_contra hge
            have hx1 : x.1 = 0 := by omega
            have hx2eq : x.2 = n := by omega
            exact hxne (Prod.ext hx1 hx2eq)
          rw [hR_lt x.2 hx2, mul_zero]
        · intro hmem; exact (hmem (by simp)).elim
      rw [hterm0, hterm1, ← hS_split]
    have hRHS_coeff : PowerSeries.coeff n
        (Sf * (1 + (p : PowerSeries ℚ_[p]) * H.map (algebraMap ℤ_[p] ℚ_[p]))) =
        (if p ∣ n then ((P.coeff (n / p) : ℤ_[p]) : ℚ_[p]) else 0) +
        (p : ℚ_[p]) * (∑ x ∈ Finset.antidiagonal n,
          (if hx : x.1 < n then
            (if p ∣ x.1 then ((a (x.1 / p) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx) : ℤ_[p]) : ℚ_[p]) else 0)
           else 0) * ((PowerSeries.coeff x.2 H : ℤ_[p]) : ℚ_[p])) := by
      rw [mul_add, mul_one, map_add]
      congr 1
      · rw [hSf]
        split_ifs with hdvd
        · have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp.out.one_lt
          rw [hP_coeff (n / p) hdiv_lt, ha (n / p) hdiv_lt]
        · rfl
      · rw [← mul_assoc, mul_comm Sf (p : PowerSeries ℚ_[p]), mul_assoc,
          show (p : PowerSeries ℚ_[p]) = PowerSeries.C (p : ℚ_[p]) by simp,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : x.1 < n
        · simp only [hx1, ↓reduceDIte]
          rw [hSf x.1, PowerSeries.coeff_map]
          split_ifs with hdvd
          · have hlt' : x.1 / p < n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx1
            rw [ha (x.1 / p) hlt']
            rfl
          · simp
        · have hx2 : x.2 = 0 := by omega
          simp only [hx1, ↓reduceDIte]
          rw [zero_mul, PowerSeries.coeff_map, hx2, hH0, map_zero, mul_zero]
    have hcoeff_eq := congrArg (PowerSeries.coeff n) heq
    rw [hSp_coeff, hRHS_coeff] at hcoeff_eq
    obtain ⟨d, hd⟩ := poly_pow_p_coeff_mod_p (p := p) P n
    let rhsSum : ℤ_[p] := ∑ x ∈ Finset.antidiagonal n,
      (if hx : x.1 < n then
        (if p ∣ x.1 then a (x.1 / p) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx) else 0)
       else 0) * PowerSeries.coeff x.2 H
    have hrhs_cast : (rhsSum : ℚ_[p]) = ∑ x ∈ Finset.antidiagonal n,
        (if hx : x.1 < n then
          (if p ∣ x.1 then ((a (x.1 / p) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx) : ℤ_[p]) : ℚ_[p]) else 0)
         else 0) * ((PowerSeries.coeff x.2 H : ℤ_[p]) : ℚ_[p]) := by
      change algebraMap ℤ_[p] ℚ_[p] rhsSum = _
      simp only [rhsSum, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx1 : x.1 < n
      · simp only [hx1, ↓reduceDIte]
        split_ifs <;> simp
      · simp [hx1]
    have hd_cast : ((P ^ p).coeff n : ℚ_[p]) -
        (if p ∣ n then ((P.coeff (n / p) : ℤ_[p]) : ℚ_[p]) else 0) =
        (p : ℚ_[p]) * (d : ℚ_[p]) := by
      have h1 := congrArg (algebraMap ℤ_[p] ℚ_[p]) hd
      simp only [map_sub, map_mul, map_natCast] at h1
      split_ifs at h1 ⊢ <;> simpa using h1
    refine ⟨rhsSum - d, ?_⟩
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    apply mul_left_cancel₀ hp_ne
    have hsub_cast : ((rhsSum - d : ℤ_[p]) : ℚ_[p]) = (rhsSum : ℚ_[p]) - (d : ℚ_[p]) :=
      map_sub (algebraMap ℤ_[p] ℚ_[p]) rhsSum d
    rw [hsub_cast, hrhs_cast]
    linear_combination hcoeff_eq - hd_cast

end DieudonneDwork

end PaperProofs
