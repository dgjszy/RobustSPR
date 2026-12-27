import SPR.N9.Prism.Physical
import SPR.N9.Prism.Windows
import SPR.N9.Prism.Charge
import SPR.N8.Horizontal.Close

/-!
# The two middle marks make the same pair of projected windows inconsistent
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Prism

noncomputable section

variable (L : Layout 5)


/-- Either inner even root on the wrong side is possible separately. The same
two projected prices and two charges preclude their conjunction. -/
theorem no_mixed (f : Pin L.D 3 false) (g : Pin L.D 4 true) : False := by
  obtain ⟨p,h⟩ := L.extract
  obtain ⟨S⟩ := h.factor_pair
  let P := h.model S
  obtain ⟨F,he⟩ := SPR.N8.Horizontal.project L.geometry
  obtain ⟨C,hc⟩ := P.project_pair he
  have hr : L.geometry.δ - L.geometry.c < L.geometry.first :=
    L.last_cost.trans_eq L.explicit_cost
  exact SPR.N8.Horizontal.Test.close ⟨F,C.N,C.np,C.nh,hc.product,hc.contact,L.first_fee he,
    he.fee' hr,hc.early,hc.middle,hc.window₁ (L.near_cost f),hc.window₀ (L.far_cost g)⟩

end
end SPR.N9.Short.Layout

