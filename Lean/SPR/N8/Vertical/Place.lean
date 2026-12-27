import SPR.N8.Vertical.Layout

/-!
# Reading all six contacts with the actual orientation
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y)

def place (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y) : Layout := by
  let f := W.atNode true
  let g := R.root true
  let B := W.band true
  have ca := h.2.2.2.2.2.2.2.1
  have cb := h.2.2.2.2.2.2.2.2.1
  have cu := h.2.2.2.2.2.2.2.2.2.1
  have cv := h.2.2.2.2.2.2.2.2.2.2.1
  have cw := h.2.2.2.2.2.2.2.2.2.2.2.1
  have cy := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sa := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have su := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sv := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sy := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ha := W.band_cmp true a 1
  have hb := W.band_cmp true b 2
  have hu := W.band_cmp true u 2
  have hv := W.band_cmp true v 3
  have hn := W.band_cmp true v 4
  have hw := W.band_cmp true w 5
  have hy := W.band_cmp true y 6
  dsimp only at ha hb hu hv hn hw hy
  rw [ca,sa] at ha
  rw [cb,sb] at hb
  rw [cu,su] at hu
  rw [cv,sv] at hv hn
  rw [cw,sw] at hw
  rw [cy,sy] at hy
  refine ⟨f a,f b,f u,f v,f w,f y,g 0,g 2,g 4,g 6,g 1,g 3,g 5,B 1 true,B 3 true,B 5 true,
    B 0 true,B 2 true,B 4 true,B 6 true,B 2 false,R.root_pos _ _,R.root_mono _ (by decide),
    (R.compare true a 1).1.mpr ?_,ha.2.mpr (by decide),W.band_lt true (by decide),
    hb.1.mpr (by decide),(R.compare true b 2).2.mpr ?_,(R.compare true u 2).1.mpr ?_,
    hu.2.mpr (by decide),W.band_lt true (by decide),hv.1.mpr (by decide),
    (R.compare true v 3).2.mpr ?_,R.root_mono _ (by decide),R.root_mono _ (by decide),
    (R.compare true w 5).1.mpr ?_,hw.2.mpr (by decide),W.band_lt true (by decide),
    hy.1.mpr (by decide),(R.compare true y 6).2.mpr ?_,R.band_le _ _ rfl,
    lt_trans (show f v < B 4 false from hn.2.mpr (by decide)) (W.band_lt true (by decide)),
    R.band_le _ _ rfl⟩
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cu]; decide
  · rw [cv]; decide
  · rw [cw]; decide
  · rw [cy]; decide

end
end SPR.N8.Vertical
