import SPR.N8.Twin.Layout

/-!
# Placing six contacts without assuming a head row

The weak crossings compare weakly to unused bands and strictly to the
selected contacts. The middle lower odd root is named z.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {d : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right d a b u v x y)

include R h in
theorem head :
    let f := W.atNode d
    let g := R.root d
    Head.Layout W d (f a) (f b) (f u) (f v) (f x) (f y)
      (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) := by
  obtain ⟨_,_,hab,_,huv,_,hxy,ca,cb,cu,cv,cx,cy,sa,sb,su,sv,sx,sy⟩ := h
  have hm := W.atNode_mono d
  have hg := R.root_mono d
  refine ⟨R.root_pos _ _,(R.compare d a 0).1.mpr ?_,hm hab,(R.compare d b 1).2.mpr ?_,
    (R.compare d u 1).1.mpr ?_,hm huv,(R.compare d v 2).2.mpr ?_,(R.compare d x 2).1.mpr ?_,
    hm hxy,(R.compare d y 3).2.mpr ?_,hg (by decide),hg (by decide),hg (by decide),
    ?_,?_,?_,?_,?_,?_,R.le_band _ _ rfl,R.band_le _ _ rfl,R.band_le _ _ rfl,
    R.le_band _ _ rfl,R.band_le _ _ rfl⟩
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cu]; decide
  · rw [cv]; decide
  · rw [cx]; decide
  · rw [cy]; decide
  · have hh := W.band_cmp d a 0
    dsimp only at hh
    rw [ca,sa] at hh
    exact hh.2.mpr (by decide)
  · have hh := W.band_cmp d b 1
    dsimp only at hh
    rw [cb,sb] at hh
    exact hh.1.mpr (by decide)
  · have hh := W.band_cmp d u 1
    dsimp only at hh
    rw [cu,su] at hh
    exact hh.2.mpr (by decide)
  · have hh := W.band_cmp d v 2
    dsimp only at hh
    rw [cv,sv] at hh
    exact hh.1.mpr (by decide)
  · have hh := W.band_cmp d x 2
    dsimp only at hh
    rw [cx,sx] at hh
    exact hh.2.mpr (by decide)
  · have hh := W.band_cmp d y 3
    dsimp only at hh
    rw [cy,sy] at hh
    exact hh.1.mpr (by decide)

def place (R : W.Regular) (h : Pattern W.chart W.left W.right d a b u v x y) : Layout :=
  let f := W.atNode d
  let g := R.root d
  let B := W.band d
  let Z := head R h
  ⟨f a,f b,f u,f v,f x,f y,g 0,g 1,g 2,g 3,g 4,g 5,g 6,B 0 true,B 2 true,
    B 4 true,B 6 true,B 1 true,B 3 true,B 5 true,B 3 false,
    Z.first,Z.ra,Z.af,Z.fb,Z.bc,Z.cu,Z.ui,W.band_lt _ (by decide),Z.fv,Z.vs,Z.sx,
    Z.xf.trans (W.band_lt d (by decide)),Z.ky,Z.ym,Z.mh,Z.hj,Z.jl,Z.mg,Z.gj,Z.last,
    W.band_lt d (by decide),Z.third,W.band_lt d (by decide),W.band_lt d (by decide),
    Z.nl,W.band_lt d (by decide)⟩

end
end SPR.N8.Twin
