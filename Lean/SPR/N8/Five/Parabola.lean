import SPR.N8.Five.Gradient

/-!
# The actual contact curve in the direct and reciprocal charts
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Data

variable (B : Data)

def curve (z : ℝ) := B.δ*(z-B.h)*(B.l-z)

theorem curveDeriv (t : ℝ) : HasDerivAt B.curve (B.δ * (B.l + B.h - 2 * t)) t := by
  have h : HasDerivAt (fun z => z-B.h) 1 t :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' t)
  convert! (h.const_mul B.δ).mul ((hasDerivAt_id' t).const_sub B.l) using 1
  ring

/-- In the original orientation the derivative of the parabola must
strictly increase between m and p, which is impossible. -/
theorem direct (h : Touch B false) (d : B.E.natDegree ≤ 3) : False := by
  have he (z : ℝ) (_ : B.y < z) :
      Interp.divisor B B.E z*B.curve z = -(B.δ*B.X z*B.E.eval z) := by
    unfold Interp.divisor curve Layout.X
    ring
  have hl := B.gradient h B.ew d he (B.curveDeriv _) (B.curveDeriv _)
  linarith only [hl,mul_lt_mul_of_pos_left B.mp B.dp]

/-- In the reversed orientation, retaining the extra factor t gives a
strict lower bound on the last root. -/
theorem reversed (h : Touch B false) {F : ℝ[X]} (w : Width F)
    (d : F.natDegree ≤ 3) (e : ∀ z, B.E.eval z = z * F.eval z) :
    3 * (B.p + B.m) < 2 * (B.l + B.h) := by
  have he (z : ℝ) (_ : B.y < z) :
      Interp.divisor B F z*(z*B.curve z) = -(B.δ*B.X z*B.E.eval z) := by
    rw [e]
    unfold Interp.divisor curve Layout.X
    ring
  have hl := B.gradient h w d he ((hasDerivAt_id' B.m).mul (B.curveDeriv _))
    ((hasDerivAt_id' B.p).mul (B.curveDeriv _))
  apply lt_of_mul_lt_mul_left _ (mul_pos B.dp (sub_pos.mpr B.mp)).le
  unfold curve at hl
  linarith only [hl]

end Data

end
end SPR.N8.Five
