import SPR.N8.Orientation.Adjacent
import SPR.N8.Middle.Path

/-!
# The positions required for 223344 and a final 7

Read seven actual rows from left to right in the chosen orientation.
Only the seven cell indices, the selected source indices, and presence
of both weak endpoints are tested. Other rows are unrestricted.
-/

namespace SPR.N8

open SPR.General View

namespace Middle

/-- A seven-row test in either order. -/
def Pattern (k : PhaseChart) (l m : ℕ) (d : Bool) (u v x y p q w : Fin k.rows) : Prop :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ u < v ∧ v < x ∧ x < y ∧ y < p ∧ p < q ∧ q < w ∧
  cell k l m d u = 2 ∧ cell k l m d v = 2 ∧ cell k l m d x = 3 ∧
  cell k l m d y = 3 ∧ cell k l m d p = 4 ∧ cell k l m d q = 4 ∧ cell k l m d w = 7 ∧
  source k l m d u = 1 ∧ source k l m d v = 3 ∧ source k l m d x = 2 ∧
  source k l m d y = 4 ∧ source k l m d p = 3 ∧ source k l m d q = 5 ∧ 6 ≤ source k l m d w

instance (k : PhaseChart) (l m : ℕ) (d : Bool) (u v x y p q w : Fin k.rows) :
    Decidable (Pattern k l m d u v x y p q w) := by unfold Pattern; infer_instance

end Middle

namespace Witness.Regular

variable {K : Box 8} {W : Witness K} (R : W.Regular)

/-- Unfold the phase positions into all inequalities used by both chords. -/
theorem middle_path {d : Bool} {u v x y p q w : Fin W.chart.rows}
    (hh : Middle.Pattern W.chart W.left W.right d u v x y p q w) :
    let f := W.atNode d
    let g := R.root d
    Middle.Path W d (f u) (f v) (f x) (f y) (f p) (f q) (f w)
      (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) := by
  obtain ⟨_,_,huv,_,hxy,_,hpq,_,cu,cv,cx,cy,cp,cq,cw,su,sv,sx,sy,sp,sq,sw⟩ := hh
  have hm := W.atNode_mono d
  have hg := R.root_mono d
  refine ⟨R.root_pos _ _,hg (by decide),(R.compare d u 1).1.mpr ?_,hm huv,
    (R.compare d v 2).2.mpr ?_,(R.compare d x 2).1.mpr ?_,hm hxy,(R.compare d y 3).2.mpr ?_,
    (R.compare d p 3).1.mpr ?_,hm hpq,(R.compare d q 4).2.mpr ?_,hg (by decide),hg (by decide),
    (R.compare d w 6).1.mpr ?_,R.band_le _ _ rfl,R.band_le _ _ rfl,R.le_band _ _ rfl,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cu]; decide
  · rw [cv]; decide
  · rw [cx]; decide
  · rw [cy]; decide
  · rw [cp]; decide
  · rw [cq]; decide
  · rw [cw]; decide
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
  · have h := W.band_cmp d p 3
    dsimp only at h
    rw [cp,sp] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp d q 4
    dsimp only at h
    rw [cq,sq] at h
    exact h.1.mpr (by decide)
  · have h := W.band_cmp d q 6
    dsimp only at h
    rw [cq,sq] at h
    exact h.2.mpr (by decide)
  · have h := W.band_cmp d w 5
    dsimp only at h
    rw [cw] at h
    exact h.1.mpr sw

end Witness.Regular
end SPR.N8
