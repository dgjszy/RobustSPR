import SPR.N9.CrossedPrice.Combine
import SPR.N9.CrossedPrice.Physical

/-!
# A six - reading obstruction independent of the unknown earlier contact

Apply the same endpoint tests in both orientations. The right - hand side
uses the lower leading coefficient, even when it differs from the upper one.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial CrossedPrice Terminal.Frame
noncomputable section
variable (M : Layout)

/-- Eliminating both the earlier contact and the quartic width shape. -/
theorem crossed_test :
    let c := M.D.w 3
    let d := M.D.w 5
    let s := M.D.w 4
    let x := M.five.t
    let z := M.first.t
    let v := M.fourH.t
    let k := (x - z) ^ 3 * (M.D.Q false false).coeff 8
    let w := M.lo * (M.D.W false).eval v
    w * panel₀ c d s v z x < k ∨ w * panel₄ c d s v z x < k * (v - z) ^ 4 := by
  obtain ⟨J, K, h⟩ := M.crossing
  obtain ⟨hz, hx⟩ := M.early_late h.early
  have hp : 0 < J.coeff 4 := by
    rw [h.early.top, M.ok.lead_eq]
    exact mul_pos M.ok.lead (M.ok.top _ _)
  have he := CrossedPrice.alternative M.width_positive M.lop h.early.sheet.degree
    M.first.pos (M.first.right 3 (by decide) (by decide))
    (M.ok.mono 3 4 (by decide) (by decide) (by decide))
    (M.four.left 4 (by decide) (by decide)) M.order_uv
    (M.first.right 5 (by decide) (by decide)) M.order_vx
    (M.five.left 5 (by decide) (by decide)) (M.five.right 7 (by decide) (by decide))
    hz hx hp (h.early.sheet.nonneg _ (M.ok.wpos 7 (by decide) (by decide)).le)
  rw [h.early.top] at he
  exact he

end
end SPR.N9.FreePin.Layout
