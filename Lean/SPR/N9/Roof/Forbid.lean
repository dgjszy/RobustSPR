import SPR.N9.Roof.Physical
import SPR.N9.Roof.Right
import SPR.N9.Roof.Fund

/-!
# The two physical tests at a common set of five coordinates
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Roof SPR.N8.Horizontal

noncomputable section

variable (L : Layout 5)

/-- The remaining comparison uses the seventh test of the nonic table. -/
theorem two_windows (f : Pin L.D 3 false) (g : Pin L.D 4 true) :
    ∃ F : Scale, Interior F := by
  obtain ⟨p,h⟩ := L.extract
  obtain ⟨S⟩ := h.split
  let P := h.model S
  obtain ⟨F,he⟩ := project L.geometry
  obtain ⟨C,hc⟩ := P.project_pair he
  have hr : L.geometry.δ - L.geometry.c < L.geometry.first :=
    L.last_cost.trans_eq L.explicit_cost
  let D : Joint := ⟨F,C.N*P.e,mul_pos C.np P.ep,hc.normalized,P.G,P.gp,P.gt.le,hc.product,
    hc.contact,L.first_fee he,he.fee' hr,hc.early,hc.window₁ (L.near_cost f),
    hc.window₀ (L.far_cost g)⟩
  exact ⟨D.scale,inside D.scale (hc.funds D.scale.limit (add_pos F.kp F.sp))⟩

end
end SPR.N9.Crown.Layout

