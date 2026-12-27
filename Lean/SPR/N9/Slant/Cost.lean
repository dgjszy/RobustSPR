import SPR.N9.Slant.Gap

/-!
# Charging the omitted power at the actual last pole
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


theorem delta_eq : delta F.h F.n F.x = F.ν - F.h * F.β := by
  have hh := F.earlyD
  unfold D big at hh
  apply mul_left_cancel₀ (mul_pos F.hp F.th).ne'
  unfold delta
  linarith only [hh]

theorem cost_lt :
    (F.t + F.w) * (F.d₃ + F.w * F.β) - F.w * F.d₀ < (F.t + F.w) * cost F.h F.n F.x F.w := by
  have hw := F.wp
  have hh := F.lateD
  unfold D V at hh
  field_simp at hh
  have he := F.delta_eq
  unfold delta at he
  apply lt_of_mul_lt_mul_left _ (add_pos zero_lt_one (mul_pos F.hp hw)).le
  unfold cost
  linarith only [hh,congrArg (fun a : ℝ => a * F.w ^ 2 * (F.w + F.t)) he]

end Axis

end
end SPR.N9.Slant

