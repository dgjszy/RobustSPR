import SPR.N9.Pair55.Price
import SPR.N9.Horizon.Center

/-!
# The lower price already exceeds the shifted cap
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable (L : Layout 5)


theorem no_five (t : Pin L.D 0 true) : False := by
  obtain ⟨p,hp⟩ := L.extract
  exact L.no_cap t hp hp.cap55

end
end SPR.N9.Crown.Layout


