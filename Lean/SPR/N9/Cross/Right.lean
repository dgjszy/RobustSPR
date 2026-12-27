import SPR.N9.Cross.Cost

/-!
# The right endpoint of the affine comparison
-/

namespace SPR.N9.Cross

noncomputable section

namespace Cost

/-- A tree of 26 rational charts. The coordinates, in order, are x,y,u,v,w,q. -/
def upper : Split.Tree :=
  .cut 4 2 1
   (.cut 1 1 2
     .ok
     (.cut 3 2 1
       (.cut 5 1 2
         (.cut 2 1 2 (.cut 1 2 1 .ok .ok) (.cut 4 1 2 .ok .ok))
         (.cut 2 1 1
           (.cut 1 2 1
             (.cut 5 2 1 .ok (.cut 4 1 2 .ok .ok))
             (.cut 4 1 1
               (.cut 5 2 1 .ok (.cut 0 2 1 .ok (.cut 3 1 2 (.cut 1 1 2 .ok .ok) .ok)))
               (.cut 5 1 2 .ok (.cut 2 1 2 .ok .ok))))
           (.cut 4 1 2 .ok .ok)))
       (.cut 0 1 1 .ok .ok)))
   (.cut 2 1 1 (.cut 1 2 1 (.cut 5 1 2 .ok .ok) (.cut 3 1 1 (.cut 5 1 2 .ok .ok) .ok)) .ok)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
-- Check all leaf polynomials and the recursive cover by reduction in the kernel.
theorem upper_ok : Split.Good (expression true) := by
  apply Split.sound (n := 6) (t := upper)
  decide +kernel

end Cost
end
end SPR.N9.Cross

