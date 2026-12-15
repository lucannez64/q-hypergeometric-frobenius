import PaperProofs.GaussOverlap
import PaperProofs.PoleClearingAndObstructions

noncomputable section
namespace PaperProofs.RigidGluing
open GaussWeight GaussPeriod GaussClearing GaussComparison GaussRestriction GaussOverlap
open PowerSeries

/-- An admissible affinoid exhaustion of an open disk: a directed family of complete
ultrametric Banach `K`-algebras with continuous restriction homomorphisms forming a
compatible projective system, equipped with compatible disk coordinates `(u_i, x_i)`. -/
structure AffinoidExhaustion (K : Type*) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] (ι : Type*) [Preorder ι] where
  Alg : ι → Type*
  [normedRing : ∀ i, NormedCommRing (Alg i)]
  [normOne : ∀ i, NormOneClass (Alg i)]
  [ultra : ∀ i, IsUltrametricDist (Alg i)]
  [alg : ∀ i, NormedAlgebra K (Alg i)]
  [complete : ∀ i, CompleteSpace (Alg i)]
  [domain : ∀ i, IsDomain (Alg i)]
  res : ∀ {i j : ι}, i ≤ j → Alg j →ₐ[K] Alg i
  res_cont : ∀ {i j : ι} (h : i ≤ j), Continuous (res h)
  res_id : ∀ i (a : Alg i), res le_rfl a = a
  res_comp : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (a : Alg k),
    res hij (res hjk a) = res (hij.trans hjk) a
  u : ∀ i, Alg i
  x : ∀ i, Alg i
  res_u : ∀ {i j : ι} (h : i ≤ j), res h (u j) = u i
  res_x : ∀ {i j : ι} (h : i ≤ j), res h (x j) = x i

attribute [instance] AffinoidExhaustion.normedRing AffinoidExhaustion.normOne
  AffinoidExhaustion.ultra AffinoidExhaustion.alg AffinoidExhaustion.complete
  AffinoidExhaustion.domain

/-- A global section of the `2 × 2` matrix sheaf on an affinoid exhaustion: a family of
matrices compatible with every restriction homomorphism. -/
def MatrixSection {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {ι : Type*} [Preorder ι] (E : AffinoidExhaustion K ι) :=
  { M : ∀ i, Matrix (Fin 2) (Fin 2) (E.Alg i) //
    ∀ {i j : ι} (h : i ≤ j) (r c : Fin 2), E.res h (M j r c) = M i r c }

/-- Global section of `N_D` on an affinoid exhaustion of the small polydisk `W_p`. -/
def periodSection {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {ι : Type*} [Preorder ι] (E : AffinoidExhaustion K ι)
    {p D h : ℕ} (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D)
    (hu : ∀ i, ‖E.u i‖ < 1) (hs : ∀ i, ‖E.u i‖ ^ (p - 1) < ‖(p:K)‖)
    (hx : ∀ i, ‖E.x i‖ < 1) : MatrixSection E :=
  ⟨fun i => value (E.u i) (E.x i) D h, fun hij r c => by
    rw [period_map (E.res hij) (E.res_cont hij) hp hK (hu _) (hs _) hnorm hh hd hc (hx _) r c,
      E.res_u hij, E.res_x hij]⟩

/-- Global section of the cleared Rees matrix `B_p(q)` on an affinoid exhaustion of the
full open unit disk `{|u|_p < 1}`. -/
def clearedSection {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {ι : Type*} [Preorder ι] (E : AffinoidExhaustion K ι)
    {p : ℕ} (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hu : ∀ i, ‖E.u i‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2) (γ : K) : MatrixSection E :=
  ⟨fun i => GaussClearing.frame p a γ (E.u i), fun hij r c => by
    rw [cleared_map (E.res hij) (E.res_cont hij) hp hK hnorm (hu _) ha hj γ r c,
      E.res_u hij]⟩

/-- Global section of the invertible overlap gauge `T_p = N_D U(h_p)` on an affinoid
exhaustion of `W_p`. -/
def overlapSection {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {ι : Type*} [Preorder ι] (E : AffinoidExhaustion K ι)
    {p D h : ℕ} (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D)
    (hu : ∀ i, ‖E.u i‖ < 1) (hs : ∀ i, ‖E.u i‖ ^ (p - 1) < ‖(p:K)‖)
    (hx : ∀ i, ‖E.x i‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2) (γ : K) : MatrixSection E :=
  ⟨fun i => transition p D h a γ (E.u i) (E.x i), fun hij r c => by
    rw [transition_map (E.res hij) (E.res_cont hij) hp hK hnorm (hu _) (hs _)
      hh hd hc (hx _) ha hj γ r c, E.res_u hij, E.res_x hij]⟩

/-- The global overlap section is invertible on every affinoid piece of the exhaustion and
satisfies the exact Frobenius overlap equation on every piece. -/
theorem overlapSection_unit_and_eq {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] {ι : Type*} [Preorder ι] (E : AffinoidExhaustion K ι)
    {p D h : ℕ} (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hh : 0 < h) (hd : h < D) (hc : p.Coprime D)
    (hu : ∀ i, ‖E.u i‖ < 1) (hs : ∀ i, ‖E.u i‖ ^ (p - 1) < ‖(p:K)‖)
    (hx : ∀ i, ‖E.x i‖ < 1) (h₀ : ∀ i, E.u i ≠ 0)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    {γ : K} (hγ : a 0 = -(1 - 1 / (p:K)) * γ) (i : ι) :
    IsUnit ((overlapSection E hp hK hnorm hh hd hc hu hs hx ha hj γ).1 i) ∧
    frobenius p D h a (E.u i) (E.x i) *
        transition p D h a γ (time p (E.u i) 1) (E.x i ^ p) =
      (overlapSection E hp hK hnorm hh hd hc hu hs hx ha hj γ).1 i *
        diag (bracket ((1 + E.u i) ^ D - 1) p) :=
  ⟨unit hp hK hnorm (hu i) (hs i) hh hd hc (hx i) (h₀ i) a γ,
   overlap hp hK hnorm (hu i) (hs i) hh hd hc (hx i) (h₀ i) ha hj hγ⟩

/-- The global cleared section satisfies the exact Frobenius equation `K_p B_p(q^p) = B_p(q) F`
and `det B_p = w(q)` on every affinoid piece of the open unit disk exhaustion. -/
theorem clearedSection_frobenius {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] {ι : Type*} [Preorder ι] (E : AffinoidExhaustion K ι)
    {p : ℕ} (hp : p.Prime) (hK : ‖(p:K)‖ < 1) (hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹)
    (hu : ∀ i, ‖E.u i‖ < 1)
    {a : ℕ → K} (ha : DiskSeries a) (hj : a 1 = a 0 / 2)
    {γ : K} (hγ : a 0 = -(1 - 1 / (p:K)) * γ) (i : ι) :
    PaperProofs.K (bracket (E.u i) p) (series a (E.u i)) *
        GaussClearing.frame p a γ (time p (E.u i) 1) =
      (clearedSection E hp hK hnorm hu ha hj γ).1 i *
        diag (p : E.Alg i) ∧
    ((clearedSection E hp hK hnorm hu ha hj γ).1 i).det = W K (E.u i) :=
  GaussClearing.matrix hp hK hnorm (hu i) ha hj hγ

/-- Local Rees-modification lattice isomorphism at a primitive `p^k`-th root of unity:
if `B(z) ∈ M_2(R)` (with `R = A[[z]]` or a local affinoid disk algebra with local parameter `z`)
has `B(z) = !![1, b; 0, w]` where `w = z * w₀` (`w₀ ∈ Rˣ`), `p^k ∈ Rˣ`, and `b + γ / p^k = z * r`,
then `M = B * diag(1, p^k)` carries the Rees basis `(e₀, z⁻¹(γ, 1)ᵗ)` via a `LinearEquiv`
onto the regular target lattice `R²`. -/
def reesMatrix {R : Type*} [CommRing R] (r w₀ pk : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, pk * r; 0, pk * w₀]

theorem reesMatrix_det_isUnit {R : Type*} [CommRing R] {r w₀ pk : R}
    (hw : IsUnit w₀) (hp : IsUnit pk) :
    IsUnit (reesMatrix r w₀ pk).det := by
  have hdet : (reesMatrix r w₀ pk).det = pk * w₀ := by
    simp [reesMatrix, Matrix.det_fin_two]
  rw [hdet]
  exact hp.mul hw

/-- Exact algebraic relation between the cleared Frobenius matrix `B * diag(1, p^k)` and the
regularized Rees matrix `reesMatrix r w₀ pk`: multiplying on the right by the Rees basis change
`!![1, γ; 0, 1]` equals `reesMatrix r w₀ pk * !![1, 0; 0, z]`. -/
theorem rees_factorization {R : Type*} [CommRing R] (z b w₀ pk γ r : R)
    (hdiv : pk * b + γ = z * (pk * r)) :
    (!![1, b; 0, z * w₀] : Matrix (Fin 2) (Fin 2) R) * !![1, 0; 0, pk] * !![1, γ; 0, 1] =
      reesMatrix r w₀ pk * !![1, 0; 0, z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reesMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdiv
  · ring

/-- The Rees-modified lattice isomorphism `R² ≃ₗ[R] R²` induced by `reesMatrix r w₀ pk`. -/
def reesLatticeEquiv {R : Type*} [CommRing R] {r w₀ pk : R}
    (hw : IsUnit w₀) (hp : IsUnit pk) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' (reesMatrix r w₀ pk))
    (Matrix.toLin' (reesMatrix r w₀ pk)⁻¹)
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (reesMatrix_det_isUnit (r := r) hw hp),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (reesMatrix_det_isUnit (r := r) hw hp),
        Matrix.toLin'_one])

end PaperProofs.RigidGluing
