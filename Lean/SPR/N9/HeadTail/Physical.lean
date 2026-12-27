import SPR.N9.HeadTail.Trace
import SPR.N9.ChordSingle.Recover

/-!
# Head and tail constraints for the two physical orientations
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

open SPR.General

theorem window_of_realization {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : direct d ∨ reciprocal d) :
    ∃ (C : Layout) (Q : ℝ[X]) (L : Twin.Pair), C.Tail Q ∧ (C.moved L).Live ∧
      (∀ t, Q.eval (t+C.pivot) = C.fee true * L.val t) ∧
      (C.p-C.x)*(C.q-C.x) < (C.j-C.x)*(C.axis L-C.x-C.z) ∧
      C.z+C.q < C.axis L ∧ (L.m+C.ω-C.j)^2 < (C.j-C.x)*(C.j-C.z) := by
  obtain ⟨C⟩ := h.elim (direct_chart R) (reciprocal_chart R)
  exact ⟨C,C.bounds⟩

end
end SPR.N9.FreePin.Layout
