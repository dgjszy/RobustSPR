import SPR.N9.Roof.Leaf
import SPR.N9.Roof.Table
import SPR.N8.Horizontal.Close

/-!
# No nonic pair of projected windows survives the seven tests
-/

namespace SPR.N9.Roof

open SPR.N8.Horizontal

theorem impossible (F : Scale) (hc : Interior F) : False :=
  coverage _ (rejected F hc) (Test.start F)

end SPR.N9.Roof

