import SPR.N9.Pane.Sector032
import SPR.N9.Pane.Sector033
import SPR.N9.Pane.Sector017
import SPR.N9.Pane.Sector036
import SPR.N9.Pane.Sector037
import SPR.N9.Pane.Sector019
import SPR.N9.Pane.Sector005
import SPR.N9.Pane.Sector096
import SPR.N9.Pane.Sector194
import SPR.N9.Pane.Sector390
import SPR.N9.Pane.Sector391
import SPR.N9.Pane.Sector196
import SPR.N9.Pane.Sector197
import SPR.N9.Pane.Sector198
import SPR.N9.Pane.Sector199
import SPR.N9.Pane.Sector025
import SPR.N9.Pane.Sector052
import SPR.N9.Pane.Sector106
import SPR.N9.Pane.Sector107
import SPR.N9.Pane.Sector027
import SPR.N9.Pane.Sector007

/-!
# Coverage of the five coordinates including their boundaries
-/

namespace SPR.N9.Pane.Cell

/-- Both alternatives are required at every fork. -/
theorem cover : Closed (some initial) :=
  Closed.both
    (.both
      (.both
        (.both (.both sector32 sector33) sector17)
        (.both (.both sector36 sector37) sector19))
      sector5)
    (.both
      (.both
        (.both
          (.both
            (.both sector96 (.both sector194 (.both sector390 sector391)))
            (.both (.both sector196 sector197) (.both sector198 sector199)))
          sector25)
        (.both (.both sector52 (.both sector106 sector107)) sector27))
      sector7)

end SPR.N9.Pane.Cell
