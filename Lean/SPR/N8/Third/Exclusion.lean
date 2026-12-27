import SPR.N8.Third.Physical
import SPR.N8.Third.Price
import SPR.N8.Orientation.EvenSigns

/-!
# The one-ended 22337 obstruction in the physical chart

Five selected rows suffice. Both diminished spectra come from the same
witness. The readings and the weak-root ordering are reconstructed on
the true axis in the given orientation.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View Third

namespace Third

/-- Positions of the two early, two middle and one late contact. -/
def Pattern (k : PhaseChart) (l n : ℕ) (d : Bool) (a b u v w : Fin k.rows) : Prop :=
  startLoss k d = 1 ∧ finishLoss k d = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < w ∧
  cell k l n d a = 2 ∧ cell k l n d b = 2 ∧ cell k l n d u = 3 ∧
  cell k l n d v = 3 ∧ cell k l n d w = 7 ∧ source k l n d a = 1 ∧
  source k l n d b = 3 ∧ source k l n d u = 2 ∧ source k l n d v = 4

instance (k : PhaseChart) (l n : ℕ) (d : Bool) (a b u v w : Fin k.rows) :
    Decidable (Pattern k l n d a b u v w) := by unfold Pattern; infer_instance

end Third

namespace Witness

variable {K : Box 8} (W : Witness K) (d : Bool)

theorem even_width_value (t : ℝ) :
    (E K d false).eval t + (ev d (evenWidth K)).eval t = (E K d true).eval t := by
  rw [← even_gap,eval_sub]
  ring

/-- Neither endpoint orientation permits the five specified positions. -/
theorem no_third (a b u v w : Fin W.chart.rows) :
    ¬ Third.Pattern W.chart W.left W.right d a b u v w := by
  rintro ⟨lo,hi,hab,_,huv,hvw,ca,cb,cu,cv,cw,sa,sb,su,sv⟩
  have R : W.OneEnd d := ⟨lo,hi⟩
  let f := W.atNode d
  have hm := W.atNode_mono d
  have order : Third.Order (f a) (f b) (f u) (f v) (R.root 1) (R.root 3) (R.root 5) (f w) := by
    refine ⟨W.atNode_pos _ _,hm hab,(R.compare b 1).2.mpr ?_,(R.compare u 1).1.mpr ?_,
      hm huv,(R.compare v 3).2.mpr ?_,R.mono (by decide),(R.compare w 5).1.mpr ?_⟩
    · rw [cb]; decide
    · rw [cu]; decide
    · rw [cv]; decide
    · rw [cw]; decide
  have hz₁ (i : Fin W.chart.rows) (h : cell W.chart W.left W.right d i = 2) :
      (R.sheet true).eval (f i) = 0 := by
    have hh := W.atNode_zero d i
    dsimp only at hh
    rw [h] at hh
    exact R.sheet_zero true (W.atNode_pos _ _) hh
  have hz₂ (i : Fin W.chart.rows) (h : cell W.chart W.left W.right d i = 3 ∨
      cell W.chart W.left W.right d i = 7) : (R.sheet false).eval (f i) = 0 := by
    have hh := W.atNode_zero d i
    dsimp only at hh
    apply R.sheet_zero false (W.atNode_pos _ _)
    rcases h with h | h <;> rw [h] at hh <;> exact hh
  obtain ⟨H,hH,eH⟩ := (R.properties true).upper (W.atNode_pos _ _) (hm hab)
    (hz₁ a ca) (hz₁ b cb)
  obtain ⟨m,e,h₁,h₂,he⟩ := (R.properties false).lower (W.atNode_pos _ _) (hm huv) (hm hvw)
    (hz₂ u (Or.inl cu)) (hz₂ v (Or.inl cv)) (hz₂ w (Or.inr cw))
  have hh : Readings (OneEnd.oddTerm W d) (E K d false) (ev d (evenWidth K)) H
      (f a) (f b) (f u) (f v) (R.root 1) (R.root 3) (R.root 5) (f w) m e := by
    refine ⟨OneEnd.odd_degree _ _,?_,?_,hH.degree,hH.top.le,hH.nonneg,h₁,h₂⟩
    · intro t
      rw [← R.eval_sheet,he]
    · intro t
      rw [even_width_value d,← R.eval_sheet,eH]
  apply hh.impossible order (W.even_width d) R.bracket.1 R.bracket.2 (OneEnd.third_zero W d)
  · rw [even_width_value d]
    have h := W.actual_even d a
    rw [ca,sa] at h
    exact h
  · rw [even_width_value d]
    have h := W.actual_even d b
    rw [cb,sb] at h
    exact h
  · have h := W.actual_even d u
    rw [cu,su] at h
    exact h
  · have h := W.actual_even d v
    rw [cv,sv] at h
    exact h

end Witness
end SPR.N8
