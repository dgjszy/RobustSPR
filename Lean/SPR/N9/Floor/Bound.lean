import SPR.N9.Floor.Bridge
import SPR.N9.Bend.Final

/-!
# Strict product floor from a non-increasing residual
-/
namespace SPR.N9.Bend
noncomputable section

open Normal Ratio Polynomial SPR.General

/-- The five inequalities in the actual reciprocal coordinates imply a contradiction. -/
theorem Five.impossible {T : Cut} {b U : ℝ} (h : Five T b U) : False :=
  Floor.Source.impossible ⟨T.Z,T.H,T.B,T.D,T.X,U,T.C,b,T.E,h.pos,T.ZH,
    T.HG.trans T.GB,T.BF.trans T.FD,T.D1,T.X1,h.XU,h.UC,h.Cb,h.bE,
    h.inverse,h.last,h.first,h.third,h.second⟩

/-- The strict lower bound (1638) holds without assuming a fourth double contact. -/
theorem Fan.product_floor (L : Fan) {q : ℝ[X]} (hq : Peel L.P q L.a L.b L.w)
    (hn : ¬ L.exceeds q) :
    (1 - L.D₀) * (L.X₀ - L.D₀) < (L.S₀ - L.D₀) * (L.P₀ - L.D₀) :=
  (L.alternative hq hn).resolve_right Five.impossible

/-- Retain the same direction, weak numerator and residual as in the ten rows. -/
theorem four_bound {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (hc : d.chart = .negative) (hd : four d) :
    ∃ (L : Fan) (q : ℝ[X]), (L.D = raw R ∨ L.D = (raw R).flip) ∧
      Result L (four d) q ∧ L.jump q < 0 ∧ 0 < L.A₂ ∧
      (1 - L.D₀) * (L.X₀ - L.D₀) < (L.S₀ - L.D₀) * (L.P₀ - L.D₀) := by
  obtain ⟨L,q,he,hq,hj,ha,ht⟩ := reduction R hc hd
  exact ⟨L,q,he,hq,hj,ha,ht.resolve_right Five.impossible⟩

end
end SPR.N9.Bend
