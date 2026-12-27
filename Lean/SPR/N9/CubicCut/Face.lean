import SPR.N9.CubicCut.Transfer

/-!
# The two sign tests in their original physical variables
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 CubicCut
variable {D : Frame} (F : D.Fifth)

def fifthSigns (t : ℝ) :=
  pass (D.β-F.u) (F.residue t) (F.piece t) F.paid (F.constantPart t-D.initial*(t-D.τ))

def sixthSigns (p q : ℝ) :=
  pass (D.β-F.v) (F.leftFee p q) (F.rightFee p q) (F.draw p q) (F.constantFee p q-1)

theorem fifth_iff (b : F.Budget) (hs : D.s < F.u) {t : ℝ} (ht : D.β < t) :
    F.possible t ↔ F.fifthSigns t := by
  have hu := F.uv.trans F.vb
  have hp := F.paid_pos b hs
  have hr : 0 < F.residue t :=
    mul_pos (mul_pos hp (sub_pos.mpr F.iu)) (sub_pos.mpr (hu.trans ht))
  have he : 0 < F.piece t := mul_pos (F.end_pos hs ht) (sub_pos.mpr D.τβ)
  exact CubicCut.criterion (sub_pos.mpr hu) hr he hp _ _

theorem sixth_iff {p q : ℝ} (h : D.Live) (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    F.allows p q ↔ F.sixthSigns p q :=
  CubicCut.criterion (sub_pos.mpr F.vb) (F.leftFee_pos h hn hj hq)
    (F.rightFee_pos hn hj hq) (F.draw_pos hn hj hq) _ _

end
end SPR.N9.Twelve.Frame.Fifth
