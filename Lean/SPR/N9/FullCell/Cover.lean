import SPR.N9.FullCell.Sector032
import SPR.N9.FullCell.Sector033
import SPR.N9.FullCell.Sector017
import SPR.N9.FullCell.Sector009
import SPR.N9.FullCell.Sector005
import SPR.N9.FullCell.Sector003

/-!
# Coverage of the five coordinates including their boundaries
-/

namespace SPR.N9.FullCell.Cell

/-- Both alternatives are required at every fork. -/
theorem cover : Closed (some initial) :=
  Closed.both
    (.both
      (.both (.both (.both sector32 sector33) sector17) sector9)
      sector5)
    sector3

end SPR.N9.FullCell.Cell
