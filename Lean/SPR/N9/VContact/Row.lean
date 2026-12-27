import SPR.N9.VContact.Unit
import SPR.N9.VContact.Transfer
import SPR.N9.Rebate.Descent

/-!
# Transfer the true fourth row to the joint chart
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open VContact

theorem av : L.a < L.v := L.aA.trans L.Av
theorem vq : L.v < L.q := L.vd.trans L.dq
theorem xvp : 0 < L.x L.v := L.x_pos L.av L.vq
theorem v1 : L.ptr L.v < 1 :=
  (div_lt_one L.xvp).mpr (by simpa only [x_A] using L.x_lt L.Av L.vq)
theorem dv' : L.ptr L.d < L.ptr L.v :=
  one_div_lt_one_div_of_lt L.xvp (L.x_lt L.vd L.dq)

theorem fourth_unit (g : L.preferred) :
    (L.ptr L.s - L.ptr L.v) * (1 - L.ptr L.h) * (1 - L.ptr L.B) *
      (L.ptr L.η - L.ptr L.v) * L.H.eval L.a <
      (L.ptr L.c - L.ptr L.v) * (1 - L.ptr L.d) * (L.ptr L.ξ - L.ptr L.v) *
        L.H₁.eval L.a := by
  let T := L.fan g
  have ht : L.atQ.Z ≤ T.tip := (T.descending L.aW₄ L.W₄q).le
  have h := transport L.atQ (T.unit_charged ht)
  have e {x : ℝ} (he : L.a < x) : L.atQ.Y (T.Y x) = L.ptr x := L.atQ_eq he.ne'
  change (L.atQ.Y (T.Y L.s) - L.atQ.Y (T.Y L.v)) *
    (1 - L.atQ.Y (T.Y L.h)) * (1 - L.atQ.Y (T.Y L.B)) *
    (L.atQ.Y (T.Y L.η) - L.atQ.Y (T.Y L.v)) * L.H.eval L.a <
    (L.atQ.Y (T.Y L.c) - L.atQ.Y (T.Y L.v)) * (1 - L.atQ.Y (T.Y L.d)) *
    (L.atQ.Y (T.Y L.ξ) - L.atQ.Y (T.Y L.v)) * L.H₁.eval L.a at h
  rw [e (L.ab.trans L.bh),e (L.ab.trans L.bB),e L.av,e (L.ab.trans L.bc),
    e (L.aρ.trans L.ρη),e (L.ab.trans L.bξ),e (L.ab.trans L.bd),
    e (L.ab.trans L.bs)] at h
  exact h

end
end SPR.N9.Residues.Row
