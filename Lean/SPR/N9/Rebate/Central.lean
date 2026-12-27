import SPR.N9.Rebate.Move
import SPR.N9.Rebate.Shadow

/-!
# The central divided difference in the joint chart
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open Rebate

theorem tilt_joint (g : L.preferred) :
    1 - L.ptr L.d < tilt (L.ptr L.B) (L.ptr L.h) (L.ptr L.d) (L.ptr L.s)
      (L.ptr L.c) (L.shadow 0) (L.shadow L.r) := by
  let T := L.fan g
  have h := (tilt_shift T.atTip T.B₀ T.H₀ T.D₀ T.S₀ T.C₀ T.offset T.beta).mp
    (tilted T.scene)
  have hq : 1 - L.atQ.Y (L.base L.d) <
      tilt (L.atQ.Y (L.base L.B)) (L.atQ.Y (L.base L.h)) (L.atQ.Y (L.base L.d))
        (L.atQ.Y (L.base L.s)) (L.atQ.Y (L.base L.c)) (L.shadow 0) (L.shadow L.r) :=
    (tilt_shift L.atQ T.B₀ T.H₀ T.D₀ T.S₀ T.C₀ T.offset T.beta).mpr h
  rw [L.atQ_eq (L.ab.trans L.bd).ne',L.atQ_eq (L.ab.trans L.bB).ne',
    L.atQ_eq (L.ab.trans L.bh).ne',L.atQ_eq (L.ab.trans L.bs).ne',
    L.atQ_eq (L.ab.trans L.bc).ne'] at hq
  exact hq

end
end SPR.N9.Residues.Row
