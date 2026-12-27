import SPR.N9.EndPair.Identity
import SPR.N9.SecondBill.Reject

/-!
# Exclude the entire reversed spanning model on its genuine lower face
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

include C in
/-- The exceptional first location may vanish. No location or angular gap
has been bounded away from its boundary by an auxiliary parameter. -/
theorem impossible : False := by
  obtain ⟨L,he,hl⟩ := C.newton
  obtain ⟨a,T,ha,hT,hf,h⟩ := C.source
  exact SecondBill.reject C.data C.αρ C.απ C.ξπ.le C.moved C.spaced C.allowance
    (C.reads he) hl (C.boost hf) (C.right_falls hT) (C.shares T)
    ha (C.firstN.trans C.Nδ) C.δLast (C.identity he h)

end Chart

end
end SPR.N9.EndPair
