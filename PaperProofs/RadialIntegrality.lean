import PaperProofs.CyclotomicIntegrality
import PaperProofs.OrbitBlocks
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

open Filter Topology Polynomial
noncomputable section
namespace PaperProofs.Radial
variable {p : ℕ} [hp : Fact p.Prime]

def ev (z : ℂ) := Polynomial.aeval (R := ℤ) z
def shift (p : ℕ) [Fact p.Prime] :=
  Polynomial.aeval (R := ℤ) (1 + PowerSeries.X : PowerSeries ℤ_[p])

inductive Den : ℤ[X] → Prop
  | one : Den 1
  | step {n : ℕ} {Q : ℤ[X]} : 0 < n → Den Q → Den (cyclotomic n ℤ * Q)

def Regular (p : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ k : ℕ, ∀ ξ : ℂ, IsPrimitiveRoot ξ (p^k) →
    Tendsto (fun r : ℝ => (1-(r:ℂ)) * f (r*ξ)) (𝓝[<] 1) (𝓝 0)

def Presents (P Q : ℤ[X]) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ev z P = ev z Q * f z

def Integral (p : ℕ) [Fact p.Prime] (f : ℂ → ℂ) : Prop :=
  ∃ P Q : ℤ[X], Presents P Q f ∧ IsUnit (shift p Q)

theorem inside {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1) :
    ev z (cyclotomic n ℤ) ≠ 0 := by
  obtain ⟨b,hb⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  intro h
  have H := congrArg (ev z) hb
  rw [map_mul,h,zero_mul,map_sub,map_one,map_pow,ev,aeval_X] at H
  have he := congrArg norm (sub_eq_zero.mp H)
  rw [norm_pow,norm_one] at he
  exact (pow_lt_one₀ (norm_nonneg _) hz hn.ne').ne he

theorem vanishes {f : ℂ → ℂ} {P Q : ℤ[X]} (h : Presents P Q f) (hr : Regular p f)
    {k : ℕ} {ξ : ℂ} (hz : IsPrimitiveRoot ξ (p^k)) (hq : ev ξ Q = 0) : ev ξ P = 0 := by
  have ha := hr k ξ hz
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hl (B : ℤ[X]) : Tendsto (fun r : ℝ => ev (r*ξ) B) (𝓝[<] 1) (𝓝 (ev ξ B)) :=
    (B.continuous_aeval.tendsto ξ).comp ht
  have he : (fun r : ℝ => ev (r*ξ) P) =ᶠ[𝓝[<] 1] fun r => ev (r*ξ) Q * f (r*ξ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr' hr0
    apply h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,
      hz.norm'_eq_one (pow_ne_zero _ hp.out.ne_zero),mul_one]
    exact hr'
  have E (z : ℂ) : ev z Q = (Q.map (algebraMap ℤ ℂ)).eval z := by
    rw [ev,aeval_def,eval_map]
  obtain ⟨U,hU⟩ := (dvd_iff_isRoot.mpr (show IsRoot (Q.map (algebraMap ℤ ℂ)) ξ
    from (E ξ).symm.trans hq))
  have hu := ((U.continuous_aeval.tendsto ξ).comp ht).mul ha
  have H := hu.const_mul (-ξ)
  rw [mul_zero,mul_zero] at H
  apply tendsto_nhds_unique ((hl P).congr' he)
  apply H.congr
  intro r
  simp only [Function.comp_apply,E,hU,eval_mul,eval_sub,eval_X,eval_C,coe_aeval_eq_eval]
  ring

theorem cancel {f : ℂ → ℂ} {P Q : ℤ[X]} (hd : Den Q)
    (h : Presents P Q f) (hr : Regular p f) : Integral p f := by
  induction hd generalizing f P with
  | one => exact ⟨P,1,h,by simp⟩
  | @step n Q hn _ ih =>
    by_cases hpow : ∃ k : ℕ, p^k = n
    · obtain ⟨k,rfl⟩ := hpow
      have hz := Complex.isPrimitiveRoot_exp (p^k) hn.ne'
      have hdvd : cyclotomic (p^k) ℤ ∣ P := by
        rw [cyclotomic_eq_minpoly hz hn]
        apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
        apply vanishes h hr hz
        rw [map_mul,ev,cyclotomic_eq_minpoly hz hn,minpoly.aeval,zero_mul]
      obtain ⟨A,rfl⟩ := hdvd
      refine ih (P := A) ?_ hr
      intro z hz'
      have hh := h z hz'
      rw [map_mul,map_mul,mul_assoc] at hh
      exact mul_left_cancel₀ (inside hn hz') hh
    · let g := fun z => ev z (cyclotomic n ℤ) * f z
      have hg : Regular p g := by
        intro k ξ hz
        have ha := hr k ξ hz
        have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio 1))
        have H := (((cyclotomic n ℤ).continuous_aeval.tendsto ξ).comp ht).mul ha
        rw [mul_zero] at H
        exact H.congr (fun r => mul_left_comm _ _ _)
      have h' : Presents P Q g := by
        intro z hz
        rw [h z hz,map_mul,mul_comm _ (ev z Q),mul_assoc]
      obtain ⟨A,B,hAB,hB⟩ := ih h' hg
      refine ⟨A,B * cyclotomic n ℤ,?_,?_⟩
      · intro z hz
        rw [hAB z hz,map_mul,mul_assoc]
      · rw [map_mul]
        exact hB.mul (cyclotomic_subst_one_add_X_isUnit hn (not_exists.mp hpow))

theorem Den.mul {A B : ℤ[X]} (ha : Den A) (hb : Den B) : Den (A*B) := by
  induction ha with
  | one => rwa [one_mul]
  | step hn _ ih => rw [mul_assoc]; exact Den.step hn ih

theorem Den.prod {ι : Type*} (s : Finset ι) (F : ι → ℤ[X])
    (h : ∀ i ∈ s, Den (F i)) : Den (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Den.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem Den.pow_sub {n : ℕ} (hn : 0 < n) : Den (X^n - 1) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hn]
  exact Den.prod _ _ fun i hi => by
    simpa using Den.step (Nat.pos_of_mem_divisors hi) Den.one

open Orbit Finset
variable {D h : ℕ}

theorem A_fraction (hd : 0 < D) (h n : ℕ) :
    ∃ P Q : ℤ[X], Den Q ∧ Presents P Q (A D h n) := by
  let a := fun j : ℕ => (1-X^(D*j+h) : ℤ[X]) * (1-X^(D*j+(D-h)))
  let b := fun j : ℕ => (X^(D*j+D)-1 : ℤ[X])^2
  refine ⟨∏ j ∈ range n, a j, ∏ j ∈ range n, b j,Den.prod _ _ ?_,?_⟩
  · intro j _
    unfold b
    rw [sq]
    exact (Den.pow_sub (by omega)).mul (Den.pow_sub (by omega))
  intro z hz
  rw [map_prod,map_prod,A,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hn : z^(D*j+D) ≠ 1 := by
    intro he
    have H := pow_lt_one₀ (norm_nonneg _) hz (show D*j+D ≠ 0 by omega)
    rw [← norm_pow,he,norm_one] at H
    exact lt_irrefl _ H
  simp only [a,b,ev,map_mul,map_sub,map_one,map_pow,aeval_X]
  rw [sub_sq_comm]
  field_simp [sub_ne_zero.mpr hn.symm]

theorem A_regular (hc : p.Coprime D) (hh : 0 < h) (hd : h < D) (n : ℕ) :
    Regular p (A D h n) := by
  intro k ξ hz
  have hm := pow_pos hp.out.pos k
  obtain ⟨t,bt,ht⟩ : ∃ t, Block (p^k) D h t ∧ t < D := by
    by_cases H : p^k = 1
    · rw [H]
      exact ⟨h,⟨by decide,Nat.coprime_one_left _,hh,hd.le,hh,hd.le,by rw [one_mul]⟩,hd⟩
    exact (transformed (by omega) (hc.pow_left k) hh hd).exists
  have L := (bt.coefficients hd ht hz (n/(p^k)) (n%(p^k)) (Nat.mod_lt n hm)).1
  rw [mul_comm (n/(p^k)),Nat.div_add_mod] at L
  have ht := ((Complex.continuous_ofReal.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))).const_sub 1
  have H := ht.mul L
  rw [Complex.ofReal_one,sub_self,zero_mul] at H
  exact H.congr (fun r => congrArg ((1-(r:ℂ)) * ·) (coeff_eq D h n ξ r))

theorem A_integral (hc : p.Coprime D) (hh : 0 < h) (hd : h < D) (n : ℕ) :
    Integral p (A D h n) := by
  obtain ⟨_,_,hq,he⟩ := A_fraction (hh.trans hd) h n
  exact cancel hq he (A_regular hc hh hd n)

theorem Integral.series {f : ℂ → ℂ} (hi : Integral p f) :
    ∃ P Q : ℤ[X], Presents P Q f ∧ IsUnit (shift p Q) ∧
      ∃! a : PowerSeries ℤ_[p], shift p Q * a = shift p P := by
  obtain ⟨P,Q,h,hq⟩ := hi
  refine ⟨P,Q,h,hq,↑hq.unit⁻¹ * shift p P,?_,?_⟩
  · dsimp only
    rw [← mul_assoc,show shift p Q * ↑hq.unit⁻¹ = 1 from hq.unit.mul_inv,one_mul]
  · intro a ha
    rw [← ha,← mul_assoc,show ↑hq.unit⁻¹ * shift p Q = 1 from hq.unit.inv_mul,one_mul]

def quotient (a b : ℕ → ℂ) : ℕ → ℂ
  | n => b n - ∑ i ∈ (range n).attach, quotient a b i.val * a (n-i.val)
termination_by n => n
decreasing_by exact mem_range.mp i.property

theorem recurrence (a b : ℕ → ℂ) (n : ℕ) :
    quotient a b n = b n - ∑ i ∈ range n, quotient a b i * a (n-i) := by
  rw [quotient,Finset.sum_attach (range n) (fun i => quotient a b i * a (n-i))]

theorem quotient_limit {a b : ℝ → ℕ → ℂ} {A B : ℕ → ℂ} (w : ℝ → ℂ)
    (ha : ∀ i, Tendsto (fun r => a r i) (𝓝[<] 1) (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun r => w r * b r i) (𝓝[<] 1) (𝓝 (B i))) (n : ℕ) :
    Tendsto (fun r => w r * quotient (a r) (b r) n) (𝓝[<] 1) (𝓝 (quotient A B n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recurrence]
    apply ((hb n).sub (tendsto_finsetSum (range n) (fun i hi =>
      (ih i (mem_range.mp hi)).mul (ha (n-i))))).congr
    intro r
    rw [recurrence,mul_sub,mul_sum]
    simp only [mul_assoc]

def spread (m : ℕ) (u v : ℕ → ℂ) (n : ℕ) := u (n/m) * v (n%m)
def sparse (m : ℕ) (u : ℕ → ℂ) (n : ℕ) := if m ∣ n then u (n/m) else 0

theorem remove_factor {m : ℕ} (hm : 0 < m) (a b v : ℕ → ℂ)
    (ha : a 0 = 1) (hv : v 0 = 1) (n : ℕ) :
    quotient (spread m a v) (spread m b v) n = sparse m (quotient a b) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recurrence]
    suffices H : ∑ i ∈ range (n+1), sparse m (quotient a b) i * spread m a v (n-i) =
        spread m b v n by
      rw [sum_range_succ,Nat.sub_self,show spread m a v 0 = 1 by simp [spread,ha,hv],
        mul_one] at H
      rw [← H]
      have hsum : ∑ i ∈ range n, quotient (spread m a v) (spread m b v) i * spread m a v (n-i) =
          ∑ i ∈ range n, sparse m (quotient a b) i * spread m a v (n-i) :=
        sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
      rw [hsum,add_sub_cancel_left]
    have eq : ∑ i ∈ range (n+1), sparse m (quotient a b) i * spread m a v (n-i) =
        ∑ j ∈ range (n/m+1), quotient a b j * a (n/m-j) * v (n%m) := by
      rw [← sum_filter_of_ne (p := fun i => m ∣ i) (by
        intro i _ h
        by_contra h'
        simp [sparse,h'] at h)]
      symm
      refine sum_bij (fun j _ => m*j) ?_ ?_ ?_ ?_
      · intro j hj
        have hle := (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp hj))
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by rwa [mul_comm])),dvd_mul_right _ _⟩
      · intro i _ j _ he
        exact Nat.eq_of_mul_eq_mul_left hm he
      · intro i hi
        obtain ⟨hi,hd⟩ := mem_filter.mp hi
        exact ⟨i/m,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Nat.le_of_lt_succ (mem_range.mp hi)))),Nat.mul_div_cancel' hd⟩
      · intro j hj
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        have eq : n-m*j = n%m + m*(n/m-j) := by
          rw [Nat.mul_sub,← Nat.add_sub_assoc (Nat.mul_le_mul_left m hj'),Nat.mod_add_div]
        simp only [sparse,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hm,spread,eq,
          Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (Nat.mod_lt n hm),zero_add,
          Nat.add_mul_mod_self_left,Nat.mod_mod,mul_assoc]
    rw [eq,← sum_mul,sum_range_succ,Nat.sub_self,ha,mul_one,recurrence a b (n/m)]
    simp [spread]

def Q (D h n : ℕ) (s : ℂ) :=
  quotient (fun j => A D h j s) (fun j => A D h j s * B D h j s) n

def J (D t : ℕ) := quotient (classical D t) (companion D t)

theorem Q_limit {m t : ℕ} {ξ : ℂ} (b : Block m D h t) (hd : h < D) (ht : t < D)
    (hz : IsPrimitiveRoot ξ m) (n : ℕ) :
    Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) m * Q D h n (r*ξ))
      (𝓝[<] 1) (𝓝 (sparse m (J D t) n)) := by
  let v := fun l => coeff D h l ξ 1
  have H (i : ℕ) := b.coefficients hd ht hz (i/m) (i%m) (Nat.mod_lt i b.hm)
  simp_rw [mul_comm (_ / m) m,Nat.div_add_mod] at H
  unfold J
  rw [← remove_factor b.hm _ _ v (by simp [classical,cprod]) (by simp [v,coeff,ratio])]
  exact quotient_limit (a := fun r j => A D h j (r*ξ))
    (b := fun r j => A D h j (r*ξ) * B D h j (r*ξ))
    (fun r => Orbit.qnum (((r:ℂ)*ξ)^D) m)
    (fun i => (H i).1.congr (fun r => coeff_eq D h i ξ r))
    (fun i => (H i).2.congr (fun r => scaled_eq hz D h i r)) n

omit hp in
theorem power_limit (hp' : 0 < p) :
    Tendsto (fun r : ℝ => r^p) (𝓝[<] 1) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((continuous_id.tendsto (1:ℝ)).pow p).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr0
    exact pow_lt_one₀ (le_of_lt hr0) hr hp'.ne'

def R (p D h b n : ℕ) (s : ℂ) :=
  Q D h n s - sparse p (fun j => Q D b j (s^p)) n / Orbit.qnum (s^D) p

theorem qnum_ne {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    Orbit.qnum z n ≠ 0 := by
  intro he
  have H := geom_sum_mul z n
  rw [← Orbit.qnum,he,zero_mul] at H
  have ht := pow_lt_one₀ (norm_nonneg _) hz hn.ne'
  rw [← norm_pow,sub_eq_zero.mp H.symm,norm_one] at ht
  exact lt_irrefl _ ht

theorem qnum_prod {z : ℂ} (hz : ‖z‖ < 1) (a b : ℕ) :
    Orbit.qnum z (a*b) = Orbit.qnum z a * Orbit.qnum (z^a) b := by
  have h : z ≠ 1 := by intro he; simp [he] at hz
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [mul_right_comm,Orbit.qnum,Orbit.qnum,geom_sum_mul,geom_sum_mul,mul_comm (z^a-1),
    Orbit.qnum,geom_sum_mul,pow_mul]

theorem path {m : ℕ} {ξ : ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot ξ m) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r:ℂ)*ξ‖ < 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr0
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,hz.norm'_eq_one hm.ne',mul_one]
  exact hr

omit hp in
theorem R_limit {m t b : ℕ} {ξ : ℂ} (pp : 0 < p)
    (u : Block (p*m) D h t) (v : Block m D b t)
    (hd : h < D) (hb : b < D) (ht : t < D)
    (hz : IsPrimitiveRoot ξ (p*m)) (n : ℕ) :
    Tendsto (fun r : ℝ => Orbit.qnum (((r:ℂ)*ξ)^D) (p*m) * R p D h b n (r*ξ))
      (𝓝[<] 1) (𝓝 0) := by
  have hξ := hz.pow_of_dvd pp.ne' (dvd_mul_right p m)
  rw [Nat.mul_div_cancel_left _ pp] at hξ
  have hq := Q_limit u hd ht hz n
  have hl : Tendsto (fun r : ℝ => Orbit.qnum ((((r:ℂ)*ξ)^p)^D) m *
      sparse p (fun j => Q D b j (((r:ℂ)*ξ)^p)) n) (𝓝[<] 1) (𝓝 (sparse (p*m) (J D t) n)) := by
    by_cases hn : p ∣ n
    · have H := (Q_limit v hb ht hξ (n/p)).comp (power_limit pp)
      simpa only [sparse,hn,ite_true,Nat.dvd_div_iff_mul_dvd hn,Nat.div_div_eq_div_mul,
        Function.comp_def,Complex.ofReal_pow,mul_pow] using H
    · have hn' : ¬ p*m ∣ n := fun he => hn (dvd_trans (dvd_mul_right p m) he)
      simp [sparse,hn,hn']
  have H := hq.sub hl
  rw [sub_self] at H
  apply H.congr'
  filter_upwards [path u.hm hz] with r hr
  have hh : ‖((r:ℂ)*ξ)^D‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (u.hh.trans hd).ne'
  have hn := qnum_ne hh pp
  rw [R,mul_sub,qnum_prod hh,pow_right_comm _ p D]
  field_simp

theorem R_regular {b : ℕ} (a : Block p D h b) (hd : h < D) (hb : b < D) (n : ℕ) :
    Regular p (R p D h b n) := by
  intro k ξ hz
  have ht := ((Complex.continuous_ofReal.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1)))
  have ht' : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ht.mul_const ξ
  cases k with
  | zero =>
    rw [pow_zero] at hz
    have e : ξ = 1 := by simpa using hz.pow_eq_one
    subst ξ
    have L (i j : ℕ) (hi : 0 < i) (hi' : i < D) :
        Tendsto (fun r : ℝ => Q D i j r) (𝓝[<] 1) (𝓝 (sparse 1 (J D i) j)) := by
      have u : Block 1 D i i :=
        ⟨by decide,Nat.coprime_one_left _,hi,hi'.le,hi,hi'.le,by rw [one_mul]⟩
      simpa [Orbit.qnum] using Q_limit u hi' hi' hz j
    have hd' : Tendsto (fun r : ℝ => Orbit.qnum ((r:ℂ)^D) p) (𝓝[<] 1) (𝓝 (p:ℂ)) := by
      simpa [Orbit.qnum] using tendsto_finsetSum (range p) (fun j _ => (ht.pow D).pow j)
    have hq : Tendsto (fun r : ℝ => sparse p (fun j => Q D b j ((r:ℂ)^p)) n)
        (𝓝[<] 1) (𝓝 (sparse p (sparse 1 (J D b)) n)) := by
      by_cases hn : p ∣ n
      · simpa only [sparse,hn,ite_true,Function.comp_def,Complex.ofReal_pow] using
          (L b (n/p) a.ht hb).comp (power_limit a.hm)
      · simp [sparse,hn]
    have H := (ht.const_sub 1).mul ((L h n a.hh hd).sub
      (hq.div hd' (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
    simpa only [Complex.ofReal_one,sub_self,zero_mul,mul_one,R,Pi.div_def] using H
  | succ k =>
    rw [pow_succ'] at hz
    have hm := pow_pos hp.out.pos k
    obtain ⟨t,u,htD⟩ : ∃ t, Block (p^k) D b t ∧ t < D := by
      by_cases H : p^k = 1
      · rw [H]
        exact ⟨b,⟨by decide,Nat.coprime_one_left _,a.ht,hb.le,a.ht,hb.le,by rw [one_mul]⟩,hb⟩
      exact (transformed (by omega) (a.cop.pow_left k) a.ht hb).exists
    have w : Block (p*p^k) D h t :=
      ⟨Nat.mul_pos a.hm hm,a.cop.mul_left u.cop,a.hh,hd.le,u.ht,htD.le,by
        rw [mul_assoc]; exact (u.residue.mul_left p).trans a.residue⟩
    let N := D*(p*p^k)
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
    have he : Orbit.qnum (((r:ℂ)*ξ)^D) (p*p^k) * (1-((r:ℂ)*ξ)^D) =
        Orbit.qnum (r:ℂ) N * (1-(r:ℂ)) := by
      rw [Orbit.qnum,Orbit.qnum,← neg_sub _ 1,← neg_sub (r:ℂ) 1,mul_neg,mul_neg,
        geom_sum_mul,geom_sum_mul,← pow_mul,mul_pow,show ξ^(D*(p*p^k)) = 1 by
          rw [pow_mul',hz.pow_eq_one,one_pow],mul_one]
    rw [Pi.div_apply,mul_right_comm,he]
    field_simp

def Cyc (f : ℂ → ℂ) : Prop := ∃ P Q : ℤ[X], Den Q ∧ Presents P Q f

namespace Cyc
variable {f g : ℂ → ℂ}

theorem poly (P : ℤ[X]) : Cyc (fun z => ev z P) :=
  ⟨P,1,Den.one,fun _ _ => by simp⟩

theorem mul (hf : Cyc f) (hg : Cyc g) : Cyc (fun z => f z * g z) := by
  obtain ⟨A,B,hB,ha⟩ := hf
  obtain ⟨C,E,hE,hc⟩ := hg
  refine ⟨A*C,B*E,hB.mul hE,?_⟩
  intro z hz
  rw [map_mul,map_mul,ha z hz,hc z hz]
  ring

theorem sub (hf : Cyc f) (hg : Cyc g) : Cyc (fun z => f z - g z) := by
  obtain ⟨A,B,hB,ha⟩ := hf
  obtain ⟨C,E,hE,hc⟩ := hg
  refine ⟨A*E-C*B,B*E,hB.mul hE,?_⟩
  intro z hz
  rw [map_sub,map_mul,map_mul,map_mul,ha z hz,hc z hz]
  ring

theorem sum (f : ℕ → ℂ → ℂ) (n : ℕ) (h : ∀ j < n, Cyc (f j)) :
    Cyc (fun z => ∑ j ∈ range n, f j z) := by
  have hz : Cyc (fun _ => 0) := by simpa using poly 0
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa [sum_range_succ] using
      (ih (fun j hj => h j (by omega))).sub (hz.sub (h n (by omega)))

theorem prod (f : ℕ → ℂ → ℂ) (n : ℕ) (h : ∀ j < n, Cyc (f j)) :
    Cyc (fun z => ∏ j ∈ range n, f j z) := by
  induction n with
  | zero => simpa using poly 1
  | succ n ih =>
    simpa [prod_range_succ] using (ih (fun j hj => h j (by omega))).mul (h n (by omega))

theorem power (a n : ℕ) : Cyc (fun z => (z^a)^n) := by
  simpa [ev,pow_mul] using poly (X^(a*n))

theorem factor (a n : ℕ) : Cyc (fun z => 1-(z^a)^n) :=
  (show Cyc (fun _ => 1) by simpa using poly 1).sub (power a n)

theorem divide (hf : Cyc f) {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    Cyc (fun z => f z / (1-(z^a)^n)) := by
  obtain ⟨A,B,hB,h⟩ := hf
  refine ⟨-A,B*(X^(a*n)-1),hB.mul (Den.pow_sub (Nat.mul_pos ha hn)),?_⟩
  intro z hz
  have hne : 1 - z^(a*n) ≠ 0 := by
    intro he
    have H := pow_lt_one₀ (norm_nonneg _) hz (Nat.mul_pos ha hn).ne'
    rw [← norm_pow,← sub_eq_zero.mp he,norm_one] at H
    exact lt_irrefl _ H
  dsimp only
  rw [map_neg,map_mul,map_sub,map_one,map_pow,ev,aeval_X,← pow_mul]
  have H := h z hz
  unfold ev at H
  rw [H,← neg_sub 1]
  field_simp

theorem period {a : ℕ} (ha : 0 < a) (hd : 0 < D) (h n : ℕ) :
    Cyc (fun z => A D h n (z^a)) := by
  unfold A
  simp_rw [sq,← div_div]
  apply prod
  intro j _
  exact (((factor a _).mul (factor a _)).divide ha (by omega)).divide ha (by omega)

theorem harmonic {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    Cyc (fun z => W (z^a) n) := (power a n).divide ha hn

theorem log_part {a : ℕ} (ha : 0 < a) (hh : 0 < h) (hd : h < D) (n : ℕ) :
    Cyc (fun z => B D h n (z^a)) := by
  unfold B
  apply mul
  · exact (power a D).sub (by simpa using poly 1)
  apply sum
  intro j _
  exact (((show Cyc (fun _ => 2) by simpa only [map_ofNat] using poly 2).mul
    (harmonic ha (by omega))).sub (harmonic ha (by omega))).sub (harmonic ha (by omega))

theorem ratio {a : ℕ} (ha : 0 < a) (hh : 0 < h) (hd : h < D) (n : ℕ) :
    Cyc (fun z => Q D h n (z^a)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold Q
    conv => arg 1; intro z; rw [recurrence]
    apply sub ((period ha (hh.trans hd) h n).mul (log_part ha hh hd n))
    apply sum
    intro i hi
    exact (ih i hi).mul (period ha (hh.trans hd) h (n-i))

end Cyc

omit hp in
theorem R_fraction {b t : ℕ} (a : Block p D h t) (hd : h < D)
    (hb0 : 0 < b) (hb : b < D) (n : ℕ) :
    Cyc (R p D h b n) := by
  have H : Cyc (fun z => Q D h n z) := by
    simpa using Cyc.ratio (show 0 < 1 by decide) a.hh hd n
  have G : Cyc (fun z => sparse p (fun j => Q D b j (z^p)) n) := by
    by_cases hn : p ∣ n
    · simpa only [sparse,hn,ite_true] using Cyc.ratio a.hm hb0 hb (n/p)
    · simpa [sparse,hn] using Cyc.poly 0
  have Dpos := a.hh.trans hd
  have K := (G.mul (show Cyc (fun z => 1-z^D) by simpa using Cyc.factor 1 D)).divide Dpos a.hm
  obtain ⟨P,Q',hd',he⟩ := H.sub K
  refine ⟨P,Q',hd',?_⟩
  intro z hz
  have h : ‖z^D‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz Dpos.ne'
  have hn := qnum_ne h a.hm
  have h1 : 1 - z^D ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  have eq : 1 - (z^D)^p = Orbit.qnum (z^D) p * (1-z^D) := by
    rw [Orbit.qnum,← neg_sub (z^D) 1,mul_neg,geom_sum_mul,neg_sub]
  rw [he z hz]
  dsimp only [R]
  rw [eq]
  field_simp

theorem R_integral {b : ℕ} (a : Block p D h b) (hd : h < D) (hb : b < D) (n : ℕ) :
    Integral p (R p D h b n) := by
  obtain ⟨_,_,hq,he⟩ := R_fraction a hd a.ht hb n
  exact cancel hq he (R_regular a hd hb n)

def Expands (p : ℕ) [Fact p.Prime] (f : ℂ → ℂ) (u : PowerSeries ℤ_[p]) : Prop :=
  ∃ P Q : ℤ[X], Presents P Q f ∧ IsUnit (shift p Q) ∧ shift p Q * u = shift p P

theorem integral_orbit (hc : p.Coprime D) (hh : 0 < h) (hd : h < D) :
    ∃ b, Block p D h b ∧ b < D ∧
      ∃ F G : PowerSeries (PowerSeries ℤ_[p]), IsUnit F ∧
        ∀ n, Expands p (A D h n) (PowerSeries.coeff n F) ∧
          Expands p (R p D h b n) (PowerSeries.coeff n G) := by
  obtain ⟨b,⟨a,hb⟩,_⟩ := transformed hp.out.one_lt hc hh hd
  have H (f : ℂ → ℂ) (hi : Integral p f) : ∃ u, Expands p f u := by
    obtain ⟨A,B,h,hB,u,hu,_⟩ := hi.series
    exact ⟨u,A,B,h,hB,hu⟩
  choose F hF using fun n => H _ (A_integral hc hh hd (n+1))
  choose G hG using fun n => H _ (R_integral a hd hb n)
  refine ⟨b,a,hb,PowerSeries.mk (Nat.casesOn · 1 F),PowerSeries.mk G,?_,?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk]
    exact isUnit_one
  intro n
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  refine ⟨?_,hG n⟩
  cases n with
  | zero => exact ⟨1,1,fun z _ => by simp [A],by simp,by simp⟩
  | succ n => exact hF n

theorem good_den {Q : ℤ[X]} (hq : IsUnit (shift p Q)) {k : ℕ} {ξ : ℂ}
    (hz : IsPrimitiveRoot ξ (p^k)) : ev ξ Q ≠ 0 := by
  intro he
  have hn := pow_pos hp.out.pos k
  have h : cyclotomic (p^k) ℤ ∣ Q := by
    rw [cyclotomic_eq_minpoly hz hn]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) he
  obtain ⟨B,rfl⟩ := h
  rw [map_mul] at hq
  have hu := isUnit_of_mul_isUnit_left hq
  rw [PowerSeries.isUnit_iff_constantCoeff] at hu
  have h0 (P : ℤ[X]) : PowerSeries.constantCoeff (shift p P) = ((P.eval 1 : ℤ) : ℤ_[p]) := by
    rw [shift,aeval_def,hom_eval₂]
    have h2 : (PowerSeries.constantCoeff (R := ℤ_[p])).comp (algebraMap ℤ (PowerSeries ℤ_[p])) =
        Int.castRingHom ℤ_[p] := RingHom.ext_int _ _
    rw [h2,eval₂_eq_sum,eval_eq_sum,Polynomial.sum_def,Polynomial.sum_def]
    simp
  rw [h0] at hu
  cases k with
  | zero => simp [cyclotomic_one] at hu
  | succ k =>
    rw [eval_one_cyclotomic_prime_pow,Int.cast_natCast] at hu
    have H := hu.map (PadicInt.toZMod (p := p))
    simp at H

theorem finite_limit {f : ℂ → ℂ} (hi : Integral p f)
    {k : ℕ} {ξ : ℂ} (hz : IsPrimitiveRoot ξ (p^k)) :
    ∃ a : ℂ, Tendsto (fun r : ℝ => f (r*ξ)) (𝓝[<] 1) (𝓝 a) := by
  obtain ⟨P,Q,h,hq⟩ := hi
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hl (B : ℤ[X]) : Tendsto (fun r : ℝ => ev (r*ξ) B) (𝓝[<] 1) (𝓝 (ev ξ B)) :=
    (B.continuous_aeval.tendsto ξ).comp ht
  have hn := good_den hq hz
  refine ⟨_,((hl P).div (hl Q) hn).congr' ?_⟩
  filter_upwards [path (pow_pos hp.out.pos k) hz,(hl Q).eventually_ne hn] with r hr hne
  rw [Pi.div_apply,h _ hr,mul_div_cancel_left₀ _ hne]

theorem J_one {t : ℕ} (ht : 0 < t) (hd : t < D) :
    J D t 1 = 1 - 2*(t:ℂ)*(D-t)/D^2 := by
  have h₁ : (t:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have h₂ : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ht.trans hd).ne'
  have h₃ : (D:ℂ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.ne')
  unfold J
  rw [recurrence,sum_range_one,recurrence _ _ 0]
  simp [classical,companion,csum,cprod,Nat.cast_sub hd.le]
  field_simp
  ring

theorem J_rigid {b t : ℕ} (ht : 0 < t) (htD : t < D) (hb : 0 < b) (hbD : b < D)
    (he : J D t 1 = J D b 1) : b = t ∨ b = D-t := by
  rw [J_one ht htD,J_one hb hbD] at he
  have hD : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ht.trans htD).ne'
  field_simp at he
  have h : ((b:ℂ)-t)*((b:ℂ)-(D-t)) = 0 := by linear_combination -he/2
  rcases mul_eq_zero.mp h with h | h
  · left; exact_mod_cast sub_eq_zero.mp h
  · right
    rw [← Nat.cast_sub htD.le] at h
    exact_mod_cast sub_eq_zero.mp h

theorem necessary {b t : ℕ} (a : Block p D h t) (hd : h < D) (ht : t < D)
    (hb : 0 < b) (hbD : b < D) (hi : Integral p (R p D h b p)) :
    b = t ∨ b = D-t := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hz : IsPrimitiveRoot ξ p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hz' : IsPrimitiveRoot ξ (p^1) := by simpa
  obtain ⟨L,hL⟩ := finite_limit hi hz'
  have htend : Tendsto (fun r : ℝ => (r:ℂ)*ξ) (𝓝[<] 1) (𝓝 ξ) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const ξ).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hd0 : Orbit.qnum (ξ^D) p = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show ξ^D ≠ 1 by
      intro he
      have H := (hz.pow_eq_one_iff_dvd D).mp he
      exact hp.out.not_dvd_one (a.cop ▸ Nat.dvd_gcd (dvd_refl p) H : p ∣ 1)))
    rw [Orbit.qnum,geom_sum_mul,zero_mul,pow_right_comm,hz.pow_eq_one,one_pow,sub_self]
  have hw := tendsto_finsetSum (range p) (fun j _ => (htend.pow D).pow j)
  change Tendsto _ _ (𝓝 (Orbit.qnum (ξ^D) p)) at hw
  rw [hd0] at hw
  have h₁ := Q_limit a hd ht hz p
  simp only [sparse,dvd_refl,ite_true,Nat.div_self a.hm] at h₁
  have B : Block 1 D b b :=
    ⟨by decide,Nat.coprime_one_left _,hb,hbD.le,hb,hbD.le,by rw [one_mul]⟩
  have h₂ : Tendsto (fun r : ℝ => Q D b 1 (((r:ℂ)*ξ)^p)) (𝓝[<] 1) (𝓝 (J D b 1)) := by
    have H := (Q_limit B hbD hbD (show IsPrimitiveRoot (1:ℂ) 1 by simp) 1).comp
      (power_limit a.hm)
    simpa [Orbit.qnum,sparse,Function.comp_def,mul_pow,hz.pow_eq_one] using H
  have H := hw.mul hL
  rw [zero_mul] at H
  apply J_rigid a.ht ht hb hbD
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (h₁.sub h₂)
  apply H.congr'
  filter_upwards [path a.hm hz] with r hr
  have hn := qnum_ne (z := ((r:ℂ)*ξ)^D) (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (a.hh.trans hd).ne') a.hm
  rw [← Orbit.qnum]
  simp only [R,sparse,dvd_refl,ite_true,Nat.div_self a.hm,mul_sub]
  rw [mul_div_assoc',mul_div_cancel_left₀ _ hn]

omit hp in
theorem complement_Q (hd : h < D) (n : ℕ) (s : ℂ) : Q D (D-h) n s = Q D h n s := by
  have he (j : ℕ) : A D (D-h) j s = A D h j s := by
    unfold A
    rw [Nat.sub_sub_self hd.le]
    apply prod_congr rfl
    intro i _
    rw [mul_comm (1-s^(D*i+(D-h)))]
  have he' (j : ℕ) : B D (D-h) j s = B D h j s := by
    unfold B
    rw [Nat.sub_sub_self hd.le]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  simp only [Q,he,he']

theorem orbit_iff {b t : ℕ} (a : Block p D h t) (hd : h < D) (ht : t < D)
    (hb : 0 < b) (hbD : b < D) :
    (∀ n, Integral p (R p D h b n)) ↔ b = t ∨ b = D-t := by
  constructor
  · exact fun H => necessary a hd ht hb hbD (H p)
  · rintro (rfl | rfl) n
    · exact R_integral a hd ht n
    · have he : R p D h (D-t) n = R p D h t n := by
        funext s
        simp only [R,complement_Q ht]
      rw [he]
      exact R_integral a hd ht n

end PaperProofs.Radial
