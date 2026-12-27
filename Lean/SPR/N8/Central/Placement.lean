import SPR.N8.Orientation.Adjacent
import SPR.N8.Central.Layout

/-!
# Placing the six rows relative to the actual axis roots

The first weak and lower even roots need not be distinct. Nor do we
require strict comparisons of weak roots with unselected band endpoints.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General View

variable {K : Box 8} (W : Witness K) {o : Bool} {a b u v x y : Fin W.chart.rows}

def place (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y) :
    Layout := by
  have cells := h.2.2.2.2.2.2.2
  have ca := cells.1
  have cb := cells.2.1
  have cu := cells.2.2.1
  have cv := cells.2.2.2.1
  have cx := cells.2.2.2.2.1
  have cy := cells.2.2.2.2.2.1
  have actual := cells.2.2.2.2.2.2
  have sa := actual.1
  have sb := actual.2.1
  have su := actual.2.2.1
  have sv := actual.2.2.2.1
  have sx := actual.2.2.2.2.1
  have sy := actual.2.2.2.2.2
  let g := R.root o
  let B := W.band o
  let f := W.atNode o
  have ha := W.band_cmp o a 1
  have hb := W.band_cmp o b 2
  have hu := W.band_cmp o u 2
  have hv := W.band_cmp o v 3
  have hx := W.band_cmp o x 3
  have hy := W.band_cmp o y 4
  dsimp only at ha hb hu hv hx hy
  rw [ca,sa] at ha
  rw [cb,sb] at hb
  rw [cu,su] at hu
  rw [cv,sv] at hv
  rw [cx,sx] at hx
  rw [cy,sy] at hy
  have αc : B 0 false < g 1 :=
    lt_of_lt_of_le (W.band_lt o (by decide : rootIndex 0 false < rootIndex 0 true))
      (R.band_le _ _ rfl)
  have ξb : B 1 true < f b := lt_trans (W.band_lt o
    (by decide : rootIndex 1 true < rootIndex 2 true)) (hb.1.mpr (by decide))
  have xk : f x < B 4 false := lt_trans (hx.2.mpr (by decide))
    (W.band_lt o (by decide : rootIndex 3 false < rootIndex 4 false))
  have hN : g 4 < B 5 true := lt_of_le_of_lt (R.le_band _ _ rfl)
    (W.band_lt o (by decide : rootIndex 5 false < rootIndex 5 true))
  have Nl : B 5 true ≤ g 6 := R.band_le _ _ rfl
  refine ⟨f a,f b,f u,f v,f x,f y,g 0,g 1,g 2,g 3,g 4,g 5,g 6,
    B 0 false,B 2 false,B 4 false,B 6 false,B 1 true,B 3 true,B 5 true,
    R.root_pos _ _,W.band_pos _ _ _,R.root_mono o (by decide),αc,
    (R.compare o a 1).1.mpr ?_,ha.2.mpr (by decide),ξb,(R.compare o b 2).2.mpr ?_,
    (R.compare o u 2).1.mpr ?_,hu.2.mpr (by decide),W.band_lt o (by decide),hv.1.mpr (by decide),
    (R.compare o v 3).2.mpr ?_,(R.compare o x 3).1.mpr ?_,xk,hy.1.mpr (by decide),
    (R.compare o y 4).2.mpr ?_,R.root_mono _ (by decide),R.root_mono _ (by decide),
    hN,Nl,W.band_lt o (by decide)⟩
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cu]; decide
  · rw [cv]; decide
  · rw [cx]; decide
  · rw [cy]; decide

end
end SPR.N8.Central
