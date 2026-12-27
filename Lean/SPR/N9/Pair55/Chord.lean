import SPR.N9.Crown.First

/-!
# Two terminal roots as poles on the initial chord
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout 5)


theorem hx : L.h < L.x := L.late.left 5 (by decide) (by decide)
theorem xγ : L.x < L.γ := L.late.before false true 2 (by decide) (by decide)
theorem n₀y : L.n₀ < L.y := L.last.after true false 2 (by decide) (by decide)
theorem γy : L.γ < L.y := L.γn₀.trans L.n₀y
theorem yj : L.y < L.j := L.last.right 6 (by decide) (by decide)



end
end SPR.N9.Crown.Layout


