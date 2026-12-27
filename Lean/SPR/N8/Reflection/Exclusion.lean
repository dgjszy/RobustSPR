import SPR.N8.Reflection.Translate
import SPR.N8.Third.Catalogue

/-!
# Removing the origin word with cells 122 and 557

The comparison uses only the first three and the last three positive
contacts. In particular, neither of the intervening rows is constrained.
A reflected polynomial can have a quartic even width, so this test is
used only on the direct zero-end chart.
-/

namespace SPR.N8

open SPR.General View

namespace Reflection

/-- Six row readings in the original orientation. -/
def Pattern (k : PhaseChart) (p q : ℕ) (a b c f s z : Fin k.rows) : Prop :=
  k.offset = 1 ∧ k.dropTop = 0 ∧
  cell k p q false a = 1 ∧ cell k p q false b = 2 ∧ cell k p q false c = 2 ∧
  cell k p q false f = 5 ∧ cell k p q false s = 5 ∧ cell k p q false z = 7 ∧
  source k p q false a = 2 ∧ source k p q false b = 1 ∧ source k p q false c = 3 ∧
  source k p q false f = 4 ∧ source k p q false s = 6

instance (k : PhaseChart) (p q : ℕ) (a b c f s z : Fin k.rows) :
    Decidable (Pattern k p q a b c f s z) := by unfold Pattern; infer_instance

/-- Retain pairs without the six forbidden readings. -/
def keep (k : PhaseChart) (p : ℕ × ℕ) : Bool :=
  let i := Early.position k
  !decide (Pattern k p.1 p.2 (i 0) (i 1) (i 2) (i 5) (i 6) (i 7))

/-- Actual survivors after the direct cubic comparison. -/
def finite (k : PhaseChart) := (Third.finite k).filter (keep k)

set_option maxHeartbeats 6000000 in
-- Evaluate all the comparisons up to the reflection, including both endpoint charts.
/-- Only one possible pair remains at the zero endpoint. -/
theorem counts :
    [ (finite .positive).length, (finite .negative).length, (finite .infinity).length,
      (finite .origin).length, (finite .both).length ] = [22,22,2,1,0] := by decide +kernel

end Reflection

namespace Witness

variable {K : Box 8} (W : Witness K)

/-- The octic low spectra from one witness exclude the six specified positions. -/
theorem no_reflection (a b c f s z : Fin W.chart.rows) :
    ¬ Reflection.Pattern W.chart W.left W.right a b c f s z := by
  rintro ⟨lo,hi,ca,cb,cc,cf,cs,cz,sa,sb,sc,sf,ss⟩
  have R : W.OneEnd false := ⟨lo,hi⟩
  let x := W.atNode false
  refine R.translated (a := x a) (b := x b) (c := x c) (f := x f) (s := x s) (z := x z)
    a ?_ ((R.compare a 0).2.mpr ?_) ((R.compare b 0).1.mpr ?_) ?_ ?_
    ((R.compare c 1).2.mpr ?_) ((R.compare f 3).1.mpr ?_) ?_ ?_
    ((R.compare s 4).2.mpr ?_) ((R.compare z 5).1.mpr ?_)
    (R.low_zero false (W.atNode_pos _ _) ?_) (R.low_zero true (W.atNode_pos _ _) ?_)
    (R.low_zero true (W.atNode_pos _ _) ?_) (R.low_zero false (W.atNode_pos _ _) ?_)
    (R.low_zero false (W.atNode_pos _ _) ?_) (R.sheet_zero false (W.atNode_pos _ _) ?_)
  · have h := W.band_cmp false a 0
    dsimp only at h
    rw [ca,sa] at h
    exact h.1.mpr (by decide)
  · rw [ca]; decide
  · rw [cb]; decide
  · have h := W.band_cmp false b 2
    dsimp only at h
    rw [cb,sb] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp false c 2
    dsimp only at h
    rw [cc,sc] at h
    exact h.1.mpr (by decide)
  · rw [cc]; decide
  · rw [cf]; decide
  · have h := W.band_cmp false f 4
    dsimp only at h
    rw [cf,sf] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp false s 4
    dsimp only at h
    rw [cs,ss] at h
    exact h.1.mpr (by decide)
  · rw [cs]; decide
  · rw [cz]; decide
  · have h := W.atNode_zero false a
    dsimp only at h
    rw [ca] at h
    exact h
  · have h := W.atNode_zero false b
    dsimp only at h
    rw [cb] at h
    exact h
  · have h := W.atNode_zero false c
    dsimp only at h
    rw [cc] at h
    exact h
  · have h := W.atNode_zero false f
    dsimp only at h
    rw [cf] at h
    exact h
  · have h := W.atNode_zero false s
    dsimp only at h
    rw [cs] at h
    exact h
  · have h := W.atNode_zero false z
    dsimp only at h
    rw [cz] at h
    exact h

theorem mem_reflection : W.cuts ∈ Reflection.finite W.chart := by
  apply List.mem_filter.mpr
  refine ⟨W.mem_third,?_⟩
  simp only [Reflection.keep,Bool.not_eq_true']
  exact decide_eq_false (W.no_reflection _ _ _ _ _ _)

end Witness
end SPR.N8
