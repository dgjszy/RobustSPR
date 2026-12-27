import SPR.N6.Algebra.Tail.QuadraticCore
import SPR.N6.Algebra.WidthCoordinates

/-! Scaling roots and squared frequency together preserves both core signs.
The three physical widths scale in degrees one, two, and three. -/
namespace SPR.N6.Tail.UpperRatio
open RootSource

set_option maxHeartbeats 12000000 in
-- Ring normalization verifies the degrees of the six original source coefficients.
theorem core_scale (low : Bool) (s a A B b c C m t : ℝ) :
    core low (s*a) (s*A) (s*B) (s*b) (s*c) (s*C) m (s*t) =
      s^10*core low a A B b c C m t := by
  have hz (d e f g h u : ℝ) :
      (if low then LowerZero.q1 else LowerZero.q0) (s*d) (s*e) (s*f) (s*g) (s*h) m (s*u) =
        s^6*(if low then LowerZero.q1 else LowerZero.q0) d e f g h m u := by
    cases low <;> simp only [Bool.false_eq_true, ite_false, ite_true, LowerZero.q0,
      LowerZero.q1, LowerZero.q00, LowerZero.q01, LowerZero.q02,
      LowerZero.q10, LowerZero.q11, LowerZero.q12] <;> ring
  have hD₁ : den1 (s*a) (s*b) (s*c) = s^2*den1 a b c := by unfold den1; ring
  have hD₂ : den2 (s*A) (s*B) (s*C) = s^2*den2 A B C := by unfold den2; ring
  have hw : weight (s*a) (s*A) (s*B) (s*b) (s*c) (s*C) m =
      s^4*weight a A B b c C m := by
    unfold weight
    simp only [← mul_sub]
    ring
  have hm : mixture (s*a) (s*A) (s*B) (s*b) (s*c) (s*C) =
      s^4*mixture a A B b c C := by unfold mixture; rw [hD₁,hD₂]; ring
  have hzero : zero low (s*a) (s*A) (s*B) (s*b) (s*c) (s*C) m (s*t) =
      s^6*zero low a A B b c C m t := by
    cases low <;> simp only [zero, Bool.false_eq_true, ite_false, ite_true, ← mul_sub] at hz ⊢ <;>
      apply hz
  rw [core, core, hD₁, hD₂, hw, hm, hzero]
  cases low <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

end SPR.N6.Tail.UpperRatio

namespace SPR.N6.OuterParameters

/-- Multiply all six roots by a common scale. -/
def scaleRoots (p : OuterParameters) (s : ℝ) : OuterParameters :=
  ⟨s*p.a,s*p.A,s*p.e,s*p.f,s*p.g,s*p.C⟩

theorem scaled_inner (p : OuterParameters) (s : ℝ) :
    (p.scaleRoots s).B = s*p.B ∧ (p.scaleRoots s).b = s*p.b ∧
    (p.scaleRoots s).c = s*p.c := by
  simp only [scaleRoots,B,b,c]
  constructor
  · ring
  constructor <;> ring

theorem scaled_widths (p : OuterParameters) (s : ℝ) :
    (p.scaleRoots s).width1 = s*p.width1 ∧
    (p.scaleRoots s).width2 = s^2*p.width2 ∧
    (p.scaleRoots s).width3 = s^3*p.width3 := by
  simp only [scaleRoots, width1, width2, width3, dq, L, B, b, c]
  constructor
  · ring
  constructor <;> ring

end SPR.N6.OuterParameters
