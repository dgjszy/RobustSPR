import SPR.N8.Head.Layout

/-!
# Reading a cell-zero row followed by three pairs

The six paired rows give the root layout without the head contact.
The first row is kept separate for the final even-width inequality.
-/

namespace SPR.N8

open SPR.General View

namespace Head

/-- Check the endpoints, weak cells and physical source cells in one orientation. -/
def Pattern (k : PhaseChart) (p q : ℕ) (d : Bool) (t a b u v x y : Fin k.rows) : Prop :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ t < a ∧ a < b ∧ b < u ∧ u < v ∧ v < x ∧ x < y ∧
  cell k p q d t = 0 ∧ cell k p q d a = 1 ∧ cell k p q d b = 1 ∧
  cell k p q d u = 2 ∧ cell k p q d v = 2 ∧ cell k p q d x = 3 ∧ cell k p q d y = 3 ∧
  source k p q d t = 1 ∧ source k p q d a = 0 ∧ source k p q d b = 2 ∧
  source k p q d u = 1 ∧ source k p q d v = 3 ∧ source k p q d x = 2 ∧ source k p q d y = 4

instance (k : PhaseChart) (p q : ℕ) (d : Bool) (t a b u v x y : Fin k.rows) :
    Decidable (Pattern k p q d t a b u v x y) := by unfold Pattern; infer_instance

end Head

namespace Witness.Regular

variable {K : Box 8} {W : Witness K} (R : W.Regular)

theorem head_layout {d : Bool} {t a b u v x y : Fin W.chart.rows}
    (hh : Head.Pattern W.chart W.left W.right d t a b u v x y) :
    let f := W.atNode d
    let g := R.root d
    Head.Layout W d (f a) (f b) (f u) (f v) (f x) (f y)
      (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) := by
  obtain ⟨_,_,_,hab,_,huv,_,hxy,_,ca,cb,cu,cv,cx,cy,_,sa,sb,su,sv,sx,sy⟩ := hh
  have hm := W.atNode_mono d
  have hg := R.root_mono d
  refine ⟨R.root_pos _ _,(R.compare d a 0).1.mpr ?_,hm hab,(R.compare d b 1).2.mpr ?_,
    (R.compare d u 1).1.mpr ?_,hm huv,(R.compare d v 2).2.mpr ?_,(R.compare d x 2).1.mpr ?_,
    hm hxy,(R.compare d y 3).2.mpr ?_,hg (by decide),hg (by decide),hg (by decide),
    ?_,?_,?_,?_,?_,?_,R.le_band _ _ rfl,R.band_le _ _ rfl,R.band_le _ _ rfl,
    R.le_band _ _ rfl,R.band_le _ _ rfl⟩
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cu]; decide
  · rw [cv]; decide
  · rw [cx]; decide
  · rw [cy]; decide
  · have h := W.band_cmp d a 0
    dsimp only at h
    rw [ca,sa] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp d b 1
    dsimp only at h
    rw [cb,sb] at h
    exact h.1.mpr (by decide)
  · have h := W.band_cmp d u 1
    dsimp only at h
    rw [cu,su] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp d v 2
    dsimp only at h
    rw [cv,sv] at h
    exact h.1.mpr (by decide)
  · have h := W.band_cmp d x 2
    dsimp only at h
    rw [cx,sx] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp d y 3
    dsimp only at h
    rw [cy,sy] at h
    exact h.1.mpr (by decide)

end Witness.Regular
end SPR.N8
