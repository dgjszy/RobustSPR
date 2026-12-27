import SPR.N9.RiseCover.Tree

/-!
# Kernel evaluation of the rational subdivision

The first few splits are supplied to the kernel separately to keep
the size of each reduction bounded. They follow exactly the same
rule as the recursive check. No outside tree or input is read.
-/

namespace SPR.N9.RiseCover

theorem descend {k : ℕ} {b : Tile}
    (hl : check k (bisect b).1 = true) (hr : check k (bisect b).2 = true) :
    check (k+1) b = true := by
  rw [check, hl, hr, Bool.and_self, Bool.or_true]

set_option maxRecDepth 32000
set_option Elab.async false
set_option maxHeartbeats 6000000 in
-- Each of the independent reductions below checks a bounded rational subtree.
/-- Evaluation of the rational tests only. The separate implication
from physical data to the failure of these tests is essential. -/
theorem closed_test : check 24 start = true := by
  apply descend
  · refine (descend ?_ (descend (descend ?_ (descend ?_ (descend ?_ ?_))) ?_)) <;> decide +kernel
  apply descend
  · refine (descend ?_ (descend ?_ (descend ?_ (descend ?_ (descend ?_ ?_))))) <;> decide +kernel
  apply descend
  · refine (descend
            (descend
              (descend
                ?_
                (descend
                  (descend ?_ (descend ?_ ?_))
                  (descend ?_ (descend ?_ (descend ?_ ?_)))))
              (descend ?_ (descend ?_ ?_)))
            ?_) <;> decide +kernel
  apply descend
  · refine (descend
            (descend
              (descend
                ?_
                (descend
                  (descend
                    (descend ?_ (descend ?_ (descend ?_ ?_)))
                    (descend ?_ (descend ?_ (descend ?_ ?_))))
                  (descend
                    (descend
                      (descend ?_ ?_)
                      (descend (descend ?_ (descend (descend ?_ ?_) ?_)) ?_))
                    (descend
                      ?_
                      (descend (descend (descend ?_ (descend ?_ ?_)) ?_) ?_)))))
              ?_)
            ?_) <;> decide +kernel
  · refine (descend
            (descend
              (descend
                (descend
                  (descend
                    ?_
                    (descend
                      (descend (descend ?_ ?_) (descend ?_ (descend ?_ ?_)))
                      (descend ?_ ?_)))
                  (descend
                    (descend ?_ ?_)
                    (descend
                      (descend
                        (descend (descend (descend ?_ ?_) ?_) (descend ?_ ?_))
                        ?_)
                      ?_)))
                ?_)
              (descend
                (descend
                  (descend
                    (descend
                      (descend ?_ ?_)
                      (descend (descend ?_ ?_) (descend (descend ?_ ?_) ?_)))
                    ?_)
                  ?_)
                (descend (descend (descend (descend ?_ ?_) ?_) (descend ?_ ?_)) ?_)))
            ?_) <;> decide +kernel

end SPR.N9.RiseCover
