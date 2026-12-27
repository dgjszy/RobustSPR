import SPR.N8.Slope.Budget
import SPR.N8.Slope.Gap

/-!
# Allocation of the same four shares to both slope tests
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

theorem delta_eq : delta F.h F.n F.x = F.ν - F.h * F.β := by
  have hh := F.earlyD
  unfold D big at hh
  apply mul_left_cancel₀ F.hp.ne'
  unfold delta
  linarith only [hh]

theorem cost_lt : F.d₃ + F.w * F.β < cost F.h F.n F.x F.w := by
  have hw := F.wp
  have hh := F.lateD
  unfold D V at hh
  field_simp at hh
  have he := F.delta_eq
  unfold delta at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+F.h*F.w from
    (add_pos zero_lt_one (mul_pos F.hp hw)).le)
  unfold cost
  linarith only [hh,congrArg (fun a : ℝ => a*F.w^2) he]

theorem budget : H F.h F.t F.w * F.β ≤ L F.h F.t F.n F.x F.w :=
  F.balance F.delta_eq F.cost_lt

end Axis

end
end SPR.N8.Slope
