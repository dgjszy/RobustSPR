import SPR.N9.Twin.Move
import SPR.N9.Twin.Power

/-!
# Simultaneous reduction of the four physical words to one scalar obstruction
-/
namespace SPR.N9.Twin
noncomputable section

open Normal Bend RatioCost Polynomial SPR.General

/-- A common necessary system. All charges, both central contacts and the
quartic inequality use the same normalized positions, in either orientation. -/
structure Necessary (P : Panel) : Prop where
  paid : P.Paid
  quartic : Quartic P
  rise : Rise P

theorem from_prefix (L : Fan) {q : ℝ[X]} (hq : Ratio.Peel L.P q L.a L.b L.w)
    (hn : ¬ L.exceeds q) : Necessary (L.panel (L.sigma_gt hq hn)) :=
  ⟨L.necessary hq hn,L.panel_quartic _,L.panel_rise _ hq hn⟩

/-- The only analytic obligation at this interface is impossibility of Necessary. -/
theorem prefix_of_empty (h : ∀ P, ¬ Necessary P) (L : Fan) {q : ℝ[X]}
    (hq : Ratio.Peel L.P q L.a L.b L.w) : L.exceeds q := by
  by_contra hn
  exact h _ (from_prefix L hq hn)

/-- Preserve the original realization while selecting its physical direction. -/
theorem four_same {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (hc : d.chart = .negative) (hd : four d) :
    ∃ (L : Fan) (q : ℝ[X]), (L.D = raw R ∨ L.D = (raw R).flip) ∧
      Result L (four d) q ∧ L.jump q < 0 ∧
      ∃ hs : 1 < L.σ, Necessary (L.panel hs) := by
  obtain ⟨L,q,he,hq⟩ := extract R hc
  obtain ⟨_,hj,hn⟩ := hq.fourth hd
  exact ⟨L,q,he,hq,hj,_,from_prefix L hq.peel hn⟩

end
end SPR.N9.Twin
