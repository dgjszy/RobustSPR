import SPR.N8.Chord.Pairing
import SPR.N8.Chord.Excess

/-!
# The two final contacts cannot stay in cell four

Contradict the slope difference by paying the common width cost at
the third actual upper root. The argument uses only five selected
contacts, with no positivity assumption on an extracted subfamily.
-/

namespace SPR.N8

open General

/-- The second contact at the lower corner contradicts the price bound. -/
theorem Back.Expanded.no_same (P : Back.Expanded) (h : P.switched = false) : False := by
  obtain ⟨F⟩ := P.sheets
  have hc := P.cost_lt
  rw [P.combine] at hc
  have h₁ := P.balance
  rw [P.decompose] at h₁
  linarith only [hc,h₁,P.defect_le F h,P.initial_pos,P.residual_ge,P.excess_ge h]

/-- The chord with terminal cells 44 is impossible in the reversed chart. -/
theorem Witness.no_same_chord {K : Box 8} (W : Witness K) (t a b x z : Fin W.chart.rows) :
    ¬ Back.Pattern W.chart W.left W.right false t a b x z := by
  intro h
  obtain ⟨P,hs⟩ := Back.physical W h
  obtain ⟨Q,hq⟩ := P.expand
  subst P
  exact Q.no_same hs

namespace Back

/-- Read the five chosen rows after reversing the word. -/
def test (k : PhaseChart) (c : ℕ × ℕ) (sw : Bool) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 sw (i 0) (i 1) (i 2) (i 5) (i 6))

/-- The four cut pairs certified by the same-corner calculation. -/
theorem same_list :
    negativeCuts.filter (fun c ↦ test .negative c false) = [(1,5),(1,6),(2,5),(2,6)] := by
  decide +kernel

end Back

theorem Witness.same_false {K : Box 8} (W : Witness K) :
    Back.test W.chart W.cuts false = false := decide_eq_false (W.no_same_chord _ _ _ _ _)

end SPR.N8
