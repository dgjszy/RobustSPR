import SPR.N8.Five.Roots
import SPR.N8.Twin.Rates

/-!
# Positions shared by the central five contacts

Both readings keep a last upper contact p. The mark m may be on
either side of j. Only its order relative to h and p is assumed.
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin

structure Layout where
  τ : ℝ
  r : ℝ
  a : ℝ
  c : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  x : ℝ
  y : ℝ
  h : ℝ
  j : ℝ
  p : ℝ
  l : ℝ
  m : ℝ
  τp : 0 < τ
  τr : τ < r
  ra : r < a
  ac : a < c
  cs : c < s
  su : s < u
  uv : u < v
  vd : v < d
  dx : d < x
  xy : x < y
  yh : y < h
  hj : h < j
  jp : j < p
  pl : p < l
  hm : h < m
  mp : m < p

namespace Layout

variable (B : Layout)

theorem τa : B.τ < B.a := B.τr.trans (B.ra)
theorem τc : B.τ < B.c := B.τr.trans (B.ra.trans (B.ac))
theorem τu : B.τ < B.u := B.τr.trans (B.ra.trans (B.ac.trans (B.cs.trans (B.su))))
theorem τv : B.τ < B.v := B.τr.trans (B.ra.trans (B.ac.trans (B.cs.trans (B.su.trans (B.uv)))))
theorem τx : B.τ < B.x := B.τv.trans (B.vd.trans B.dx)
theorem au : B.a < B.u := B.ac.trans (B.cs.trans (B.su))
theorem av : B.a < B.v := B.ac.trans (B.cs.trans (B.su.trans (B.uv)))
theorem ax : B.a < B.x := B.ac.trans (B.cs.trans (B.su.trans (B.uv.trans (B.vd.trans (B.dx)))))
theorem cu : B.c < B.u := B.cs.trans (B.su)
theorem cv : B.c < B.v := B.cs.trans (B.su.trans (B.uv))
theorem cx : B.c < B.x := B.cs.trans (B.su.trans (B.uv.trans (B.vd.trans (B.dx))))
theorem cd : B.c < B.d := B.cs.trans (B.su.trans (B.uv.trans (B.vd)))
theorem sv : B.s < B.v := B.su.trans (B.uv)
theorem ux : B.u < B.x := B.uv.trans (B.vd.trans (B.dx))
theorem uy : B.u < B.y := B.uv.trans (B.vd.trans (B.dx.trans (B.xy)))
theorem vx : B.v < B.x := B.vd.trans (B.dx)
theorem vy : B.v < B.y := B.vd.trans (B.dx.trans (B.xy))
theorem vh : B.v < B.h := B.vd.trans (B.dx.trans (B.xy.trans (B.yh)))
theorem vj : B.v < B.j := B.vd.trans (B.dx.trans (B.xy.trans (B.yh.trans (B.hj))))
theorem vl : B.v < B.l := B.vj.trans (B.jp.trans B.pl)
theorem dj : B.d < B.j := B.dx.trans (B.xy.trans (B.yh.trans (B.hj)))
theorem xj : B.x < B.j := B.xy.trans (B.yh.trans (B.hj))
theorem yj : B.y < B.j := B.yh.trans (B.hj)
theorem yp : B.y < B.p := B.yh.trans (B.hj.trans (B.jp))
theorem yl : B.y < B.l := B.yh.trans (B.hj.trans (B.jp.trans (B.pl)))
theorem hl : B.h < B.l := B.hj.trans (B.jp.trans (B.pl))
theorem jl : B.j < B.l := B.jp.trans (B.pl)
theorem vm : B.v < B.m := B.vd.trans (B.dx.trans (B.xy.trans (B.yh.trans (B.hm))))
theorem xm : B.x < B.m := B.xy.trans (B.yh.trans (B.hm))
theorem ym : B.y < B.m := B.yh.trans (B.hm)
theorem ml : B.m < B.l := B.mp.trans (B.pl)

theorem rpos : 0 < B.r := B.τp.trans (B.τr)
theorem apos : 0 < B.a := B.rpos.trans (B.ra)
theorem cpos : 0 < B.c := B.apos.trans (B.ac)
theorem spos : 0 < B.s := B.cpos.trans (B.cs)
theorem upos : 0 < B.u := B.spos.trans (B.su)
theorem vpos : 0 < B.v := B.upos.trans (B.uv)
theorem dpos : 0 < B.d := B.vpos.trans (B.vd)
theorem xpos : 0 < B.x := B.dpos.trans (B.dx)
theorem ypos : 0 < B.y := B.xpos.trans (B.xy)
theorem hpos : 0 < B.h := B.ypos.trans (B.yh)
theorem pj : 0 < B.j := B.hpos.trans (B.hj)
theorem ppos : 0 < B.p := B.pj.trans (B.jp)
theorem lpos : 0 < B.l := B.ppos.trans (B.pl)
theorem pm' : 0 < B.m := B.hpos.trans (B.hm)

def U (t : ℝ) := (t-B.u)*(t-B.v)
def V (t : ℝ) := (t-B.x)*(t-B.y)
def T (t : ℝ) := t*((B.c-t)*(B.d-t)*(B.j-t))
def X (t : ℝ) := (B.r-t)*(B.s-t)*(B.h-t)*(B.l-t)
def R (L : Pair) (t : ℝ) := (t-B.τ)^2*L.val t
def S (L : Pair) (t : ℝ) := B.V t^2*B.R L t

end Layout

end
end SPR.N8.Five
