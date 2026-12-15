import PaperProofs.GaussPeriod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace PaperProofs.GaussComparison
open GaussPeriod Fundamental Finset PowerSeries
variable {A L : Type*} [NormedCommRing A] [Field L] (f : A →+* L)
  {u : A} {D h : ℕ}

theorem image (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n)) (hu : f u ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    f (bracket u n) = ((1+f u)^n-1)/f u ∧
    f (Ring.inverse (bracket u n)) = f u/((1+f u)^n-1) ∧ (1+f u)^n ≠ 1 := by
  have E := congrArg f (step u n)
  simp only [map_mul,map_sub,map_pow,map_add,map_one] at E
  have h₀ := (H n hn).map f
  have ha := mul_ne_zero hu h₀.ne_zero
  rw [E] at ha
  have hi := congrArg f (Ring.mul_inverse_cancel _ (H n hn))
  rw [map_mul,map_one] at hi
  refine ⟨(eq_div_iff hu).mpr ((mul_comm _ _).trans E), (eq_div_iff ha).mpr ?_, sub_ne_zero.mp ha⟩
  rw [← E,mul_comm, mul_assoc,hi,mul_one]

theorem term_eq (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n)) (hu : f u ≠ 0)
    (hh : 0 < h) (hd : h < D) (n : ℕ) :
    f (rising u D h n * rising u D (D-h) n) =
      term ((1+f u)^h) ((1+f u)^(D-h)) ((1+f u)^D) n := by
  rw [rising,rising,map_mul,map_prod,map_prod,← prod_mul_distrib,term]
  apply prod_congr rfl
  intro i _
  have E := image f H hu (Nat.mul_pos (hh.trans hd) (Nat.succ_pos i))
  rw [map_mul,map_mul,(image f H hu (show 0<h+D*i by omega)).1,
    (image f H hu (show 0<D-h+D*i by omega)).1,E.2.1,← pow_mul,← pow_mul,← pow_add,← pow_add]
  have h₀ := sub_ne_zero.mpr E.2.2
  have h₁ := sub_ne_zero.mpr E.2.2.symm
  field_simp
  ring

theorem frac_eq (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n)) (hu : f u ≠ 0)
    (hd : 0 < D) {n : ℕ} (hn : 0 < n) :
    f (frac u D n) = ((1+f u)^D-1)*w ((1+f u)^n) := by
  have E := image f H hu hn
  rw [frac,map_neg,map_mul,map_mul,map_pow,map_add,map_one,(image f H hu hd).1,E.2.1,w]
  have h₀ := sub_ne_zero.mpr E.2.2
  have h₁ := sub_ne_zero.mpr E.2.2.symm
  field_simp
  ring

theorem correction_eq (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n)) (hu : f u ≠ 0)
    (hh : 0 < h) (hd : h < D) (n : ℕ) :
    f (correction u D h n) = harm ((1+f u)^h) ((1+f u)^(D-h)) ((1+f u)^D) n := by
  rw [correction,map_sum,harm,mul_sum]
  apply sum_congr rfl
  intro i _
  have E := frac_eq f H hu (hh.trans hd) (Nat.mul_pos (hh.trans hd) (Nat.succ_pos i))
  rw [map_sub,map_sub,map_mul,map_ofNat,E,
    frac_eq f H hu (hh.trans hd) (show 0<h+D*i by omega),
    frac_eq f H hu (hh.trans hd) (show 0<D-h+D*i by omega),← pow_mul,← pow_mul,← pow_add,← pow_add]
  ring

theorem entry_eq (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n)) (hu : f u ≠ 0)
    (hh : 0 < h) (hd : h < D) (n : ℕ) (i j : Fin 2) :
    f (entry u D h n i j) =
      coeff n (N ((1+f u)^h) ((1+f u)^(D-h)) ((1+f u)^D) i j) := by
  have E := term_eq f H hu hh hd n
  rw [map_mul] at E
  fin_cases i <;> fin_cases j <;>
    simp [entry,N,delta,F,G,coeff_rescale,qnum,E,correction_eq f H hu hh hd]

def frame (u : A) (D h : ℕ) (i j : Fin 2) : PowerSeries A :=
  mk (fun n => entry u D h n i j)

theorem determinant [IsDomain A] (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n)) (hu : u ≠ 0)
    (hh : 0 < h) (hd : h < D) :
    (1-X) * (frame u D h 0 0 * frame u D h 1 1 - frame u D h 0 1 * frame u D h 1 0) = 1 := by
  let g := algebraMap A (FractionRing A)
  have hg := IsFractionRing.injective A (FractionRing A)
  have h₀ : g u ≠ 0 := (map_ne_zero_iff g hg).mpr hu
  have e (i j : Fin 2) : map g (frame u D h i j) =
      N ((1+g u)^h) ((1+g u)^(D-h)) ((1+g u)^D) i j := by
    ext n
    rw [coeff_map,frame,coeff_mk,entry_eq g H h₀ hh hd]
  apply map_injective g hg
  rw [map_mul,map_sub,map_one,map_X,map_sub,map_mul,map_mul,e,e,e,e]
  have P := parameters hh hd (s:=1+g u) (fun n hn => (image g H h₀ hn).2.2)
  simpa only [Matrix.det_fin_two] using (wronskian P 0).1

theorem ones (P : PowerSeries A) (H : (1-X)*P = 1) (n : ℕ) :
    coeff n P = 1 := by
  rw [sub_mul,one_mul] at H
  induction n with
  | zero =>
    have e := congrArg constantCoeff H
    simpa [coeff_zero_eq_constantCoeff] using e
  | succ n ih =>
    have e := congrArg (coeff (n+1)) H
    rw [map_sub,coeff_succ_X_mul,ih,coeff_one] at e
    simpa [sub_eq_zero] using e

theorem product [CompleteSpace A] (P Q : PowerSeries A) (x : A)
    (hp : Summable fun n => ‖coeff n P * x^n‖)
    (hq : Summable fun n => ‖coeff n Q * x^n‖) :
    HasSum (fun n => coeff n (P*Q) * x^n)
      ((∑' n, coeff n P * x^n) * ∑' n, coeff n Q * x^n) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq]
  have e := (summable_sum_mul_antidiagonal_of_summable_norm' hp hp.of_norm hq hq.of_norm).hasSum
  refine e.congr_fun ?_
  intro n
  rw [coeff_mul,sum_mul]
  apply sum_congr rfl
  intro a ha
  have E := mem_antidiagonal.mp ha
  rw [← E,pow_add]
  ring

def value (u x : A) (D h : ℕ) : Matrix (Fin 2) (Fin 2) A :=
  fun i j => ∑' n, entry u D h n i j * x^n

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
  [IsDomain A] {p : ℕ}

theorem evaluated (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hu : ‖u‖ < 1)
    (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) {x : A} (hx : ‖x‖ < 1)
    (h₀ : u ≠ 0) : (1-x) * (value u x D h).det = 1 := by
  have H (i j : Fin 2) : Summable fun n => ‖coeff n (frame u D h i j) * x^n‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ (Analytic.linearMajorant ((D:ℝ)+1) ‖x‖ (norm_nonneg _) hx)
    intro n
    rw [frame,coeff_mk]
    exact (norm_mul_le _ _).trans (mul_le_mul (bound hp hK hu hs hnorm hh hd hc n i j)
      (_root_.norm_pow_le _ _) (norm_nonneg _) (by positivity))
  have E := (product _ _ x (H 0 0) (H 1 1)).sub (product _ _ x (H 0 1) (H 1 0))
  have B := determinant (fun n hn => (estimates hp hK hu hs hn).1) h₀ hh hd
  have T : HasSum (fun n : ℕ => x^n) (value u x D h).det := by
    rw [Matrix.det_fin_two]
    simp only [value]
    unfold frame at B
    simp only [frame,coeff_mk] at E
    refine E.congr_fun ?_
    intro n
    rw [← sub_mul,← map_sub,ones _ B,one_mul]
  rw [← T.tsum_eq,mul_neg_geom_series x hx]

end PaperProofs.GaussComparison
