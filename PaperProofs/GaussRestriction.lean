import PaperProofs.GaussClearing
import PaperProofs.GaussComparison

noncomputable section
namespace PaperProofs.GaussRestriction
open GaussWeight GaussPeriod GaussClearing
variable {K A B : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra K A]
  [CompleteSpace A] [IsDomain A] [NormedCommRing B] [NormedAlgebra K B]
  (f : A →ₐ[K] B) {u x : A} {p D h : ℕ}

omit [IsDomain A] [IsUltrametricDist A] [IsUltrametricDist K] [CharZero K] in
theorem series_map (hf : Continuous f) {a : ℕ → K} (ha : DiskSeries a) (hu : ‖u‖ < 1) :
    f (series a u) = series a (f u) := by
  have H := (converges ha hu).hasSum.map f hf
  simpa only [Function.comp_apply,series,map_mul,map_pow,AlgHom.commutes] using H.tsum_eq.symm

omit [CompleteSpace A] [IsDomain A] [IsUltrametricDist A] [NormOneClass A]
  [IsUltrametricDist K] [CharZero K] in
theorem entry_map (H : ∀ n : ℕ, 0 < n → IsUnit (bracket u n))
    (hh : 0 < h) (hd : h < D) (n : ℕ) (i j : Fin 2) :
    f (entry u D h n i j) = entry (f u) D h n i j := by
  have hb (m : ℕ) : f (bracket u m) = bracket (f u) m := by simp [bracket]
  have hi {m : ℕ} (hm : 0 < m) :
      f (Ring.inverse (bracket u m)) = Ring.inverse (bracket (f u) m) := by
    have hu := (H m hm).map f
    rw [← hb]
    apply hu.mul_right_inj.mp
    rw [← map_mul,Ring.mul_inverse_cancel _ (H m hm),map_one,Ring.mul_inverse_cancel _ hu]
  have hr (k : ℕ) : f (rising u D k n) = rising (f u) D k n := by
    rw [rising,map_prod,rising]
    apply Finset.prod_congr rfl
    intro l _
    rw [map_mul,hb,hi (Nat.mul_pos (hh.trans hd) (Nat.succ_pos l))]
  have he {m : ℕ} (hm : 0 < m) : f (frac u D m) = frac (f u) D m := by
    rw [frac,map_neg,map_mul,map_mul,hb,map_pow,map_add,map_one,hi hm,frac]
  have hc : f (correction u D h n) = correction (f u) D h n := by
    rw [correction,map_sum,correction]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_sub,map_sub,map_mul,map_ofNat,he (Nat.mul_pos (hh.trans hd) (Nat.succ_pos l)),
      he (show 0<h+D*l by omega),he (show 0<D-h+D*l by omega)]
  fin_cases i <;> fin_cases j <;> simp [entry,hr,hc]

theorem period_map (hf : Continuous f) (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hu : ‖u‖ < 1) (hs : ‖u‖^(p-1) < ‖(p:K)‖) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D) (hx : ‖x‖ < 1) (i j : Fin 2) :
    f (GaussComparison.value u x D h i j) = GaussComparison.value (f u) (f x) D h i j := by
  have H := (GaussPeriod.normal hp hK hu hs hnorm hh hd hc hx i j).hasSum.map f hf
  have E := entry_map f (fun n hn => (estimates hp hK hu hs hn).1) hh hd
  simpa only [Function.comp_apply,GaussComparison.value,map_mul,map_pow,E] using H.tsum_eq.symm

theorem cleared_map (hf : Continuous f) (hp : p.Prime) (hK : ‖(p:K)‖ < 1)
    (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹) (hu : ‖u‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    (γ : K) (i j : Fin 2) :
    f (frame p a γ u i j) = frame p a γ (f u) i j := by
  have hw {z : A} (hz : ‖z‖ < 1) : f (W K z) = W K (f z) :=
    series_map f hf (linear _ (log_bound hp hK hnorm)) hz
  have E : f (∑' n, summand p a u n) = ∑' n, summand p a (f u) n := by
    rw [← ((GaussClearing.normal hp hK hnorm hu ha hj).of_norm.hasSum.map f hf).tsum_eq]
    apply tsum_congr
    intro n
    have H := (disk hu p n).trans_lt hu
    simp only [Function.comp_apply,summand,forcing,map_mul,map_sub,map_pow,hw H,
      series_map f hf ha H,scale,AlgHom.commutes]
    simp [time]
  have hU : f (upper p a γ u) = upper p a γ (f u) := by
    rw [upper,map_add,E,map_add,map_neg,map_mul,map_mul,hw hu,AlgHom.commutes,
      AlgHom.commutes,upper]
  fin_cases i <;> fin_cases j <;> simp [frame,hU,hw hu]

end PaperProofs.GaussRestriction
