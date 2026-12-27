import SPR.N8.Horizontal.Layout

/-!
# Extracting the root order in either reading
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)

def place (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y) : Layout := by
  let f := W.atNode o
  let g := R.root o
  let B := W.band o
  have ha := W.band_cmp o a 0
  have hb := W.band_cmp o b 0
  have hu := W.band_cmp o u 1
  have hv := W.band_cmp o v 2
  have hw := W.band_cmp o w 4
  have hy := W.band_cmp o y 4
  have hi := W.band_cmp o v 3
  have cells := h.2.2.2.2.2.2.2
  have signs := cells.2.2.2.2.2.2
  have ca := cells.1
  have cb := cells.2.1
  have cu := cells.2.2.1
  have cv := cells.2.2.2.1
  have cw := cells.2.2.2.2.1
  have cy := cells.2.2.2.2.2.1
  have sa := signs.1
  have sb := signs.2.1
  have su := signs.2.2.1
  have sv := signs.2.2.2.1
  have sw := signs.2.2.2.2.1
  have sy := signs.2.2.2.2.2
  dsimp only at ha hb hu hv hw hy hi
  rw [ca,sa] at ha
  rw [cb,sb] at hb
  rw [cu,su] at hu
  rw [cv,sv] at hv hi
  rw [cw,sw] at hw
  rw [cy,sy] at hy
  refine ⟨f a,f b,f u,f v,f w,f y,g 0,g 1,g 2,g 3,g 4,g 5,g 6,
    B 0 true,B 2 true,B 4 true,B 6 true,B 1 true,B 3 true,B 5 true,
    R.root_pos _ _,(R.compare o a 0).1.mpr ?_,ha.2.mpr (by decide),hb.1.mpr (by decide),
    (R.compare o b 1).2.mpr ?_,(R.compare o u 1).1.mpr ?_,hu.2.mpr (by decide),
    W.band_lt o (by decide),hv.1.mpr (by decide),(R.compare o v 2).2.mpr ?_,
    R.root_mono _ (by decide),R.root_mono _ (by decide),(R.compare o w 4).1.mpr ?_,
    hw.2.mpr (by decide),hy.1.mpr (by decide),(R.compare o y 5).2.mpr ?_,
    R.root_mono _ (by decide),hi.2.mpr (by decide),lt_of_le_of_lt (R.band_le o true (i := 3)
      (j := 4) rfl) ((R.compare o w 4).1.mpr (by rw [cw]; decide)),
    W.band_lt o (by decide),W.band_lt o (by decide),R.le_band _ _ rfl,
    R.le_band _ _ rfl,R.band_le _ _ rfl⟩
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cu]; decide
  · rw [cv]; decide
  · rw [cw]; decide
  · rw [cy]; decide

end
end SPR.N8.Horizontal
