import SPR.N8.Grid33.Locate

/-!
# Locating the common final six contacts
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Roots

variable {K : Box 8} {u : Shift.Run K} (T : Roots u)

/-- The two lower-even pairs force both the central and terminal pole positions. -/
structure Chain (g : u.Grid) : Prop where
  sw : T.s < g.x 3
  wi : g.x 3 < T.i
  Av : T.A < g.x 4
  vd : g.x 4 < T.d
  dx : T.d < g.x 5
  xk : g.x 5 < T.k
  ny : T.n < g.x 6
  yj : g.x 6 < T.j
  jp : T.j < g.x 7
  pN : g.x 7 < T.N
  dq : T.δ < g.x 8
  ql : g.x 8 < T.l

/-- Start at p to exclude the last positive region of the divided lower axis. -/
theorem chain {g : u.Grid} (hc : pair u.cuts) (R : Rows g) : T.Chain g := by
  have wv : g.x 3 < g.x 4 := g.ordered (by decide)
  have vx : g.x 4 < g.x 5 := g.ordered (by decide)
  have xy : g.x 5 < g.x 6 := g.ordered (by decide)
  have yp : g.x 6 < g.x 7 := g.ordered (by decide)
  have pq : g.x 7 < g.x 8 := g.ordered (by decide)
  have pd : g.x 7 < T.δ :=
    (T.upperNeg R.p.E).elim (fun h => h.2.trans (T.pg.trans T.gd)) And.right
  have xo := xy.trans (yp.trans (pd.trans T.dO))
  have x := (T.lowerPos R.x.E).resolve_right xo.not_gt
  have v := (T.lowerPos R.v.E).resolve_right (vx.trans xo).not_gt
  have wi := (T.lowerNeg R.w.E).resolve_right fun h =>
    (wv.trans (vx.trans x.2)).not_gt h.1
  have xk := ((T.minusNeg R.x.H).resolve_right
    (x.2.trans (T.Yg.trans T.gn)).not_gt).2
  have av := ((T.plusPos R.v.H).resolve_left (T.xi.trans v.1).not_gt).1
  have vd := ((T.weakHNeg R.v.Q).resolve_right
    (v.2.trans (T.Yg.trans T.gj)).not_gt).2
  have dx := ((T.weakHPos R.x.Q).resolve_left (T.ci.trans x.1).not_gt).1
  have gy := ((T.upperNeg R.y.E).resolve_left fun h =>
    (T.pi.trans (x.1.trans xy)).not_gt h.2).1
  have ny := (T.minusNeg R.y.H).resolve_left fun h =>
    (T.kY.trans (T.Yg.trans gy)).not_gt h.2
  have yj := ((T.weakHPos R.y.Q).resolve_left (T.ci.trans (x.1.trans xy)).not_gt).2
  have jp := (T.weakHNeg R.p.Q).resolve_left fun h =>
    (dx.trans (xy.trans yp)).not_gt h.2
  have pN := ((T.plusPos R.p.H).resolve_left
    (T.xi.trans (x.1.trans (xy.trans yp))).not_gt).2
  have gq := gy.trans (yp.trans pq)
  have dq := ((T.upperPos R.q.E).resolve_left
    (T.rπ.trans (T.pg.trans gq)).not_gt).resolve_left fun h => gq.not_gt h.2
  have ql := ((T.weakENeg hc R.q.P).resolve_left fun h =>
    (T.sh.trans (T.hn.trans (T.nN.trans (T.Nd.trans dq)))).not_gt h.2).2
  have ξw := ((T.plusNeg R.w.H).resolve_right
    (wi.trans (T.iA.trans T.AN)).not_gt).1
  have sw := (((T.weakEPos hc R.w.P).resolve_left
    (T.rη.trans (T.ex.trans ξw)).not_gt).resolve_right
      (wi.trans (T.ik.trans (T.kh.trans T.hl))).not_gt).1
  exact ⟨sw,wi,av,vd,dx,xk,ny,yj,jp,pN,dq,ql⟩

end Roots

end
end SPR.N8.Grid33
