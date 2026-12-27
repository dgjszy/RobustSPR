import SPR.N8.Head.Factor
import SPR.N8.ThreePairs.Product
import SPR.N8.Orientation.Adjacent

/-!
# Six-row geometry shared by the head and the middle chord

Read the 11, 22 and 33 pairs, retaining the first weak even root, the
third upper even root and the last weak odd root in both comparisons.
All comparisons between reference roots and source bands are closed.
-/

namespace SPR.N8.Head

open Polynomial SPR.General SPR.General.RadiusBound View

/-- The cuts and comparison positions for six successive contacts. -/
structure Layout {K : Box 8} (W : Witness K) (d : Bool)
    (a b u v x y r c s m h j l : ℝ) : Prop where
  first : 0 < r
  ra : r < a
  ab : a < b
  bc : b < c
  cu : c < u
  uv : u < v
  vs : v < s
  sx : s < x
  xy : x < y
  ym : y < m
  mh : m < h
  hj : h < j
  jl : j < l
  af : a < W.band d 0 true
  ob : W.band d 1 false < b
  ui : u < W.band d 1 true
  fv : W.band d 2 true < v
  xf : x < W.band d 2 false
  ky : W.band d 3 true < y
  mid : m ≤ W.band d 4 false
  third : W.band d 3 false ≤ h
  gj : W.band d 4 true ≤ j
  last : j ≤ W.band d 6 true
  nl : W.band d 5 true ≤ l

namespace Layout

variable {K : Box 8} {W : Witness K} {d : Bool} {a b u v x y r c s m h j l : ℝ}
  (z : Layout W d a b u v x y r c s m h j l)

include z

theorem ap : 0 < a := z.first.trans z.ra
theorem bu : b < u := z.bc.trans z.cu
theorem fb : W.band d 0 true < b := (W.band_lt d (by decide)).trans z.ob
theorem uf : u < W.band d 2 true := z.ui.trans (W.band_lt d (by decide))
theorem vx : v < x := z.vs.trans z.sx
theorem cx : c < x := z.cu.trans (z.uv.trans z.vx)
theorem im : W.band d 1 true < m :=
  (W.band_lt d (by decide)).trans (z.fv.trans (z.vx.trans (z.xy.trans z.ym)))
theorem mg : m < W.band d 4 true :=
  z.mid.trans_lt (W.band_lt d (by decide))
theorem bg : b < W.band d 4 true :=
  z.bc.trans (z.cx.trans (z.xy.trans (z.ym.trans z.mg)))
theorem vk : v < W.band d 3 true := z.vx.trans (z.xf.trans (W.band_lt d (by decide)))

theorem order : Chord.Order W d u v x y l c m j :=
  ⟨z.uv,z.vx,z.xy,z.fb.trans z.bu,z.fv,z.xf,z.ky,z.gj.trans_lt z.jl,
    z.ym.trans_le z.mid,z.cu,z.ym,z.mid,z.mh.trans z.hj,z.jl⟩

end Layout

end SPR.N8.Head
