import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace PaperProofs.Tate
open Polynomial
noncomputable section

/-- For j=A/B the three derivatives have numerators C,D,E over B²,B³,B⁴.
The target twice the Schwarzian times x²(1-x)² is 1-4ab x(1-x).
We use a=1/d and b=(d-1)/d. All denominators have been cleared. -/
def pullback (d A B : ℤ[X]) : Prop :=
  let C := derivative A * B - A * derivative B
  let D := derivative C * B - 2*C*derivative B
  let E := derivative D * B - 3*D*derivative B
  let W := A^2*(A-1728*B)^2
  let T := X*(1-X)
  d^2*T^2*((2*E*C-3*D^2)*W + (A^2-1968*A*B+2654208*B^2)*C^4) =
    (d^2-4*(d-1)*T)*B^2*C^2*W

set_option maxHeartbeats 6000000 in
theorem schwarzian3 : pullback 3 (27*(9-8*X)^3) (X^3*(1-X)) := by
  simp [pullback,derivative_mul,derivative_pow]
  ring

set_option maxHeartbeats 6000000 in
theorem schwarzian4 : pullback 4 (64*(4-3*X)^3) (X^2*(1-X)) := by
  simp [pullback,derivative_mul,derivative_pow]
  ring

set_option maxHeartbeats 6000000 in
theorem schwarzian6 : pullback 6 432 (X*(1-X)) := by
  simp [pullback,derivative_mul]
  ring

end
end PaperProofs.Tate
