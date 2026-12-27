import SPR.N9.Initial115.Real

/-!
# Initial price and terminal gap for both one-ended physical charts
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

open SPR.General
theorem front_and_back {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : direct d ∨ reciprocal d) :
    ∃ C : Layout, C.Front ∧ (C.q-C.j)^2 < (C.j-C.z)*(C.j-C.x) := by
  obtain ⟨C⟩ := h.elim (direct_chart R) (reciprocal_chart R)
  exact ⟨C,C.front,C.narrow_tail⟩

end
end SPR.N9.FreePin.Layout
