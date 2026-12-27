import SPR.N8.Grid33.Chain

/-!
# The first three contacts and the zero allowed in the first row
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Roots

variable {K : Box 8} {u : Shift.Run K} (T : Roots u)

/-- The initial three readings need different brackets only for b. -/
structure Head (g : u.Grid) : Prop where
  zr : g.x 0 < T.r
  ra : T.r < g.x 1
  ar : g.x 1 < T.ρ
  cs : T.c < T.s
  bs : g.x 2 < T.s
  first : u.cuts = (3,6) → g.x 0 = 0 ∧ T.η < g.x 2 ∧ g.x 2 < T.c
  second : u.cuts = (2,6) → T.π < g.x 2

theorem head {g : u.Grid} (hc : pair u.cuts) (R : Rows g) : T.Head g := by
  have za : g.x 0 < g.x 1 := g.ordered (by decide)
  have ab : g.x 1 < g.x 2 := g.ordered (by decide)
  have bw : g.x 2 < g.x 3 := g.ordered (by decide)
  have bi := bw.trans (T.chain hc R).wi
  have ai := ab.trans bi
  have ae := (T.minusPos R.a.H).resolve_right fun h => (ai.trans T.ik).not_gt h.1
  have ap := ae.trans (T.ex.trans T.xp)
  have ar := (T.upperPos R.a.E).resolve_right fun h =>
    h.elim (fun hh => ap.not_gt hh.1) (ap.trans (T.pg.trans T.gd)).not_gt
  have ha := (T.weakENeg hc R.a.P).resolve_right fun h =>
    (ai.trans (T.ik.trans T.kh)).not_gt h.1
  have zr := (T.weakEPos hc R.z.P).resolve_right fun h =>
    h.elim (fun hh => (za.trans ha.2).not_gt hh.1)
      (za.trans (ha.2.trans (T.sh.trans T.hl))).not_gt
  have cs := ((T.weakENeg hc T.Pc).resolve_right fun h =>
    (T.ci.trans (T.ik.trans T.kh)).not_gt h.1).2
  have bp : u.P.eval (g.x 2) < 0 :=
    hc.elim (fun h => (R.b h).P) (fun h => (R.B h).P)
  have bs := ((T.weakENeg hc bp).resolve_right fun h =>
    (bi.trans (T.ik.trans T.kh)).not_gt h.1).2
  refine ⟨zr,ha.1,ar,cs,bs,?_,?_⟩
  · intro h
    refine ⟨g.at_origin (by rw [h]; decide),?_,?_⟩
    · exact ((T.minusNeg (R.b h).H).resolve_right (bi.trans (T.ik.trans T.kn)).not_gt).1
    · exact (T.weakHPos (R.b h).Q).resolve_right fun hh => (bi.trans T.id).not_gt hh.1
  · intro h
    have xb := ((T.plusNeg (R.B h).H).resolve_right (bi.trans (T.iA.trans T.AN)).not_gt).1
    exact (((T.upperPos (R.B h).E).resolve_left
      (T.re.trans (T.ex.trans xb)).not_gt).resolve_right
      (bi.trans (T.iY.trans (T.Yg.trans T.gd))).not_gt).1

end Roots

end
end SPR.N8.Grid33
