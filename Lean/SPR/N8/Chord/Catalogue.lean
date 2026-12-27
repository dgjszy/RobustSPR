import SPR.N8.Chord.Same
import SPR.N8.Chord.Switched

/-!
# Six exclusions by the reversed chord

Use the same five actual positions on each word. The check is performed
in the negative-first chart, without making an assertion about the same
cells with different heights.
-/

namespace SPR.N8

open General

theorem Witness.no_switch_chord {K : Box 8} (W : Witness K) (t a b x z : Fin W.chart.rows) :
    ¬ Back.Pattern W.chart W.left W.right true t a b x z := by
  intro h
  obtain ⟨P,hs⟩ := Back.physical W h
  obtain ⟨Q,hq⟩ := P.expand
  subst P
  exact Q.no_switch hs

theorem Witness.switch_false {K : Box 8} (W : Witness K) :
    Back.test W.chart W.cuts true = false := decide_eq_false (W.no_switch_chord _ _ _ _ _)

namespace Back

/-- The two pairs using the fourth-degree residual in the changed corner. -/
theorem switch_list :
    negativeCuts.filter (fun c ↦ test .negative c true) = [(3,5),(3,6)] := by decide +kernel

def keep (c : ℕ × ℕ) : Bool := !(test .negative c true || test .negative c false)

/-- Remaining cuts in the negative-first chart. -/
def negative := negativeCuts.filter keep

theorem negative_eq : negative =
    [(0,3),(0,9),(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),
     (3,7),(3,8),(3,9),(4,8),(5,8),(6,8),(7,8),(9,9)] := by decide +kernel

end Back

/-- The two reversed chord tests apply to all negative-first witnesses. -/
theorem Witness.mem_back {K : Box 8} (W : Witness K) (h : W.chart = .negative)
    (hc : W.cuts ∈ negativeCuts) : W.cuts ∈ Back.negative := by
  have ha := W.same_false
  have hb := W.switch_false
  rw [h] at ha hb
  exact List.mem_filter.mpr ⟨hc,by simp [Back.keep,ha,hb]⟩

end SPR.N8
