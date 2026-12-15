import PaperProofs.Fundamental
noncomputable section
namespace PaperProofs.Bidisk
open Filter Topology Finset Orbit

variable {r : ℝ} {s : ℂ} {D h : ℕ}

theorem small (hs : ‖s‖ ≤ r) (hr : r < 1) {i j : ℕ} (hi : j ≤ i) :
    ‖s^i‖ ≤ r^j := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hs _).trans
    (pow_le_pow_of_le_one ((norm_nonneg _).trans hs) hr.le hi)

theorem denom (hs : ‖s‖ ≤ r) (hr : r < 1) {i : ℕ} (hi : 0 < i) :
    1-r ≤ ‖1-s^i‖ := by
  have H := norm_sub_norm_le (1:ℂ) (s^i)
  rw [norm_one] at H
  have E := small hs hr hi
  rw [pow_one] at E
  linarith

theorem factor (hs : ‖s‖ ≤ r) (hr : r < 1) {i k j : ℕ} (hi : j ≤ i)
    (hk : j ≤ k) (hk' : 0 < k) :
    ‖(1-s^i)/(1-s^k)‖ ≤ Real.exp (2*r^j/(1-r)) := by
  have H := denom hs hr hk'
  have H' : (1-s^k) ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show (1-s^i)/(1-s^k) = (s^k-s^i)/(1-s^k)+1 by field_simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_one]
  refine le_trans (add_le_add_left ?_ _) (Real.add_one_le_exp _)
  exact div_le_div₀ (by have := (norm_nonneg _).trans hs; positivity) (by linarith [norm_sub_le (s^k) (s^i),small hs hr hi,small hs hr hk])
    (by linarith) H

theorem sum_bound (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr0 hr]
  exact (summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ (by intros; positivity)

theorem period (hh : 0 < h) (hd : h < D) (hs : ‖s‖ ≤ r) (hr : r < 1) (n : ℕ) :
    ‖A D h n s‖ ≤ Real.exp (4/(1-r) * (1-r)⁻¹) := by
  have hD (j : ℕ) : j ≤ D*j := Nat.le_mul_of_pos_left j (by omega)
  rw [A,norm_prod]
  calc
    _ ≤ ∏ j ∈ range n, Real.exp (4/(1-r)*r^j) := by
      apply prod_le_prod₀ (by intros; positivity)
      intro j _
      have hj := hD j
      rw [sq,← div_mul_div_comm,norm_mul]
      convert mul_le_mul (factor hs hr (i:=D*j+h) (k:=D*j+D) (j:=j) (by omega)
        (by omega) (by omega)) (factor hs hr (i:=D*j+(D-h)) (k:=D*j+D) (j:=j)
        (by omega) (by omega) (by omega)) (norm_nonneg _) (Real.exp_pos _).le using 1
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sum_bound ((norm_nonneg _).trans hs) hr n) (by exact div_nonneg (by norm_num) (by linarith)))

theorem classical_limit (hh : 0 < h) (hd : h < D) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n, A D h n r * x^n)
      (fun x => ∑' k, classical D h k * x^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} ∧
    TendstoUniformlyOn (fun (r : ℝ) x => ∑' n, A D h n r * B D h n r * x^n)
      (fun x => ∑' k, companion D h k * x^k)
      (𝓝[<] 1) {x : ℂ | ‖x‖ ≤ ρ} := by
  have b : Block 1 D h h := ⟨by decide,by simp,hh,hd.le,hh,hd.le,by rw [one_mul]⟩
  have hz : IsPrimitiveRoot (1:ℂ) 1 := by simp
  simpa [poly,coeff_eq,scaled_eq hz,Orbit.qnum,A] using b.radial hd hd hz hρ hr

theorem logarithm (hh : 0 < h) (hd : h < D) (hs : ‖s‖ ≤ r) (hr : r < 1) (n : ℕ) :
    ‖B D h n s‖ ≤ 2*(4/(1-r)*(1-r)⁻¹) := by
  have hr0 := (norm_nonneg _).trans hs
  have hp := sub_pos.mpr hr
  have bound (j i : ℕ) (hi : j < i) : ‖W s i‖ ≤ r^j/(1-r) := by
    rw [W,norm_div]
    exact div_le_div₀ (by positivity) (small hs hr hi.le) hp (denom hs hr (by omega))
  rw [B,norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num)
  · have H := small hs hr (show 0 ≤ D by omega)
    rw [pow_zero] at H
    linarith [norm_sub_le (s^D) 1,norm_one (α:=ℂ)]
  calc
    _ ≤ ∑ j ∈ range n, 4/(1-r)*r^j := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j _
      have hj := Nat.le_mul_of_pos_left j (by omega : 0 < D)
      have H := norm_sub_le (2*W s (D*j+D)) (W s (D*j+h))
      rw [norm_mul,Complex.norm_two] at H
      rw [show 4/(1-r)*r^j = 4*(r^j/(1-r)) by ring]
      refine (norm_sub_le _ _).trans ?_
      have H₁ := bound j (D*j+D) (by omega)
      have H₂ := bound j (D*j+h) (by omega)
      have H₃ := bound j (D*j+(D-h)) (by omega)
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_bound hr0 hr n) (by positivity)

theorem normal (hh : 0 < h) (hd : h < D) (hr : r < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr' : ρ < 1) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (s x : ℂ), ‖s‖ ≤ r → ‖x‖ ≤ ρ → ∀ n : ℕ,
      ‖A D h n s * x^n‖ + ‖A D h n s * B D h n s * x^n‖ ≤ M n := by
  let c := 4/(1-r)*(1-r)⁻¹
  refine ⟨fun n => (Real.exp c + Real.exp c*(2*c))*ρ^n,
    (summable_geometric_of_lt_one hρ hr').mul_left _,?_⟩
  intro s x hs hx n
  simp only [norm_mul,norm_pow,← add_mul]
  have H := period hh hd hs hr n
  exact mul_le_mul (add_le_add H (mul_le_mul H (logarithm hh hd hs hr n)
    (norm_nonneg _) (Real.exp_pos _).le)) (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (by positivity) (by have := sub_pos.mpr hr; unfold c; positivity)

end PaperProofs.Bidisk
