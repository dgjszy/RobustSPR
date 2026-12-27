import SPR.N8.Hermite445.Quadratic

/-!
# Read the value and slope of the remainder at b
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial

namespace Arc

variable {a b : ℝ} {k : ℝ → ℝ} (A : Arc) (F : Jet a b k)

theorem second_value : k b-(k a+(b-a)*F.l) = (b-a)^2*F.p := by
  linear_combination F.base + (b-a)*F.lo

theorem second_grad : F.r-F.l = 2*(b-a)*F.p + (b-a)^2*F.u := by
  linear_combination F.lo + F.hi + (b-a)*F.diff

variable (hab : a < b) (ha : A.Touch k a) (hb : A.Touch k b)

include hab ha hb

theorem read_second : A.rem F b = A.D b*F.p := by
  apply mul_left_cancel₀ (sq_pos_of_pos (sub_pos.mpr hab)).ne'
  linear_combination hb.eq - A.expand F ha b + A.D b * second_value F

theorem read_grad : A.rise F b = A.slope b*F.p + A.D b*F.u := by
  apply mul_left_cancel₀ (sq_pos_of_pos (sub_pos.mpr hab)).ne'
  linear_combination A.tangent hb F.right - A.expand_grad F ha b +
    A.slope b * second_value F + A.D b * second_grad F -
    2*(b-a) * A.read_second F hab ha hb

/-- The two pole residues are expressed using the same divided differences. -/
theorem roots :
    A.W A.s = (A.s-a)^2*(A.s-b)^2*(1+F.p+(b-A.r)*F.u) ∧
    A.W A.r = (a-A.r)^2*(b-A.r)^2*(1+F.p-(A.s-b)*F.u) := by
  have he := A.read_second F hab ha hb
  have hg := A.read_grad F hab ha hb
  constructor
  · rw [A.expand F ha, A.translate, he, hg, D, D, slope]
    ring
  · rw [A.expand F ha, A.translate, he, hg, D, D, slope]
    ring

end Arc

end
end SPR.N8.Hermite445
