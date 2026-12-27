import SPR.N9.Shoulder.Estimate
import SPR.N9.Origin.Late
import SPR.N9.Origin.Translate
import SPR.N9.Return.Width

/-!
# The very same nonic width supplies both terminal values in either chart
-/

namespace SPR.N9.Shoulder

noncomputable section


open Polynomial Shift Origin SPR.N8

variable (B : Block)

theorem translated : Middle.Width (taylor B.ε B.W) :=
  moved_width B.ep ⟨(natDegree_sub_le _ _).trans
    (max_le (B.valid.deg false true) (B.valid.deg false false)),B.valid.widths false,
    B.valid.pos false⟩

theorem edge {t : ℝ} (ht : B.H'.eval t = 0) :
    B.W.eval t = B.H.coeff 4 * (t - B.ε) * (t - B.ξ) * (t - B.β) * (B.N - t) := by
  rw [Block.W,Data.W,eval_sub,ht,Block.H,B.valid.edge_eval false false]
  unfold Block.ε Block.ξ Block.β Block.N
  ring

theorem late :
    B.H.coeff 4 * (B.x - B.ε) * (B.x - B.ξ) * (B.x - B.β) * (B.N - B.x) < B.W.eval B.x := by
  have ha : 0 < B.H'.eval B.x :=
    B.valid.third false true (B.ξ'i.trans (B.raw.iv.trans B.raw.vx)) B.xβ'
  rw [Block.W,Data.W,eval_sub,Block.H,B.valid.edge_eval false false]
  unfold Block.ε Block.ξ Block.β Block.N
  unfold Block.H' at ha
  linarith only [ha]

theorem moved_chord :
    (B.N' - B.ε) * B.W.eval B.x ≤ (B.N' - B.ε - (B.x - B.ε)) * B.W.eval B.ε+
      (B.x - B.ε) * B.W.eval B.N' := by
  have hx : B.ε < B.x :=
    B.ee'.trans (B.e'r.trans (B.raw.rs.trans B.raw.sx))
  have hG : B.x < B.N' := B.raw.xy.trans (B.raw.yh.trans B.hN')
  have hh := Return.chord_zero (translated B).coeff (sub_pos.mpr hx)
    (sub_lt_sub_right hG B.ε)
  rwa [moved,moved,taylor_eval,zero_add] at hh

/-- The translated term includes the full constant of the physical quartic. -/
def source : Source where
  x := B.x - B.ε
  u := B.u - B.ε
  v := B.v - B.ε
  h := B.h - B.ε
  G := B.N' - B.ε
  N := B.N - B.ε
  ξ := B.ξ - B.ε
  β := B.β - B.ε
  δ := B.ε' - B.ε
  C := B.H.coeff 4
  w := B.W.eval B.ε
  X := B.W.eval B.x
  Y := B.W.eval B.N'
  dp := sub_pos.mpr B.ee'
  dξ := sub_lt_sub_right (B.e'r.trans (B.raw.rc.trans (B.raw.ca.trans B.aξ))) _
  ξu := sub_lt_sub_right (B.raw.ξb.trans (B.raw.bs.trans B.raw.su)) _
  uβ := sub_lt_sub_right (B.raw.ui.trans B.raw.iβ) _
  βv := B.shape.βv
  vx := B.shape.vx
  xh := B.shape.xy.trans B.shape.yh
  hG := sub_lt_sub_right B.hN' _
  GN := sub_lt_sub_right B.N'N _
  cp := B.valid.top false false
  first := by
    simp only [sub_sub_sub_cancel_right]
    have he := edge B (t := B.ε') (B.valid.root false true 0)
    have hh := B.valid.width_mono false B.ep B.ee'.le
    apply hh.trans
    rw [he]
    exact le_of_eq (by ring)
  read := by
    simp only [sub_sub_sub_cancel_right]
    exact late B
  last := by
    simp only [sub_sub_sub_cancel_right]
    exact edge B (B.valid.root false true 3)
  start := B.valid.width_mono false B.ep
    (B.ee'.trans (B.e'r.trans (B.raw.rs.trans B.raw.sx))).le
  finish := B.valid.width_mono false B.late.pos
    (B.raw.xy.trans (B.raw.yh.trans B.hN')).le
  chord := moved_chord B
end
end SPR.N9.Shoulder

