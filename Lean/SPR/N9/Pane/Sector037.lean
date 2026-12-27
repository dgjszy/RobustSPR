import SPR.N9.Pane.Region

/-!
# Dyadic comparison on the branch LLRLR

L and R choose the closed lower and upper halves after three contractions.
Each hole of the subdivision is filled by computing both children down to
strict rejection. The kernel checks the same comparisons in every sector.
-/

namespace SPR.N9.Pane.Cell

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 160000000 in
-- The budget covers all the subdivisions under this prefix.
/-- Both comparisons exclude the entire branch LLRLR. -/
theorem sector37 : Closed (region [false,false,true,false,true]) := by
  refine Closed.both
    (.both
      (.both (.both ?_ ?_) ?_)
      (.both
        (.both
          ?_
          (.both
            ?_
            (.both (.both ?_ ?_) (.both (.both ?_ ?_) (.both ?_ ?_)))))
        (.both
          (.both ?_ (.both ?_ ?_))
          (.both
            (.both (.both ?_ ?_) (.both ?_ ?_))
            (.both
              (.both (.both ?_ ?_) ?_)
              (.both (.both ?_ (.both ?_ ?_)) (.both (.both ?_ ?_) ?_)))))))
    (.both ?_ (.both ?_ (.both ?_ ?_)))
  all_goals
    apply Closed.checked
    decide +kernel

end SPR.N9.Pane.Cell
