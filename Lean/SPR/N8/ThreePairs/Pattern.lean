import SPR.N8.ThreePairs.Transfer
import SPR.N8.ThreePairs.Signs
import SPR.N8.Orientation.Middle
import SPR.N8.Early.Pattern

/-!
# Three successive pairs and one late row

The first two pairs determine the early comparison. Two actual zeros of
the lower-even upper-odd spectrum then give the strict middle chord
comparison. The late row uses the same upper corner as the middle pair.
Only these seven rows enter the argument, in either reading.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View

namespace Chord

/-- A test that only examines the selected seven indices and their cells. -/
def Pattern (k : PhaseChart) (p q : ℕ) (d : Bool) (a b u v x y w : Fin k.rows) : Prop :=
  startLoss k d = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < x ∧ x < y ∧ y < w ∧
  cell k p q d a = 1 ∧ cell k p q d b = 1 ∧ cell k p q d u = 2 ∧
  cell k p q d v = 2 ∧ cell k p q d x = 3 ∧ cell k p q d y = 3 ∧ cell k p q d w = 6 ∧
  source k p q d b = 2 ∧ source k p q d u = 1 ∧ source k p q d v = 3 ∧
  source k p q d x = 2 ∧ source k p q d y = 4 ∧ 5 ≤ source k p q d w

instance (k : PhaseChart) (p q : ℕ) (d : Bool) (a b u v x y w : Fin k.rows) :
    Decidable (Pattern k p q d a b u v x y w) := by unfold Pattern; infer_instance

end Chord

namespace Witness

variable {K : Box 8} (W : Witness K) (d : Bool)

theorem third_cell (i : Fin W.chart.rows)
    (hc : cell W.chart W.left W.right d i = 3) :
    let t := W.atNode d i
    let P := ev d (evenAxis W.poly)
    let Q := od d (oddAxis W.poly)
    0 < P.eval t ∧ Q.eval t < 0 ∧
      P.eval t * (E K d false).eval t + t * Q.eval t * (H K d true).eval t = 0 := by
  have he := W.weak_even d i
  have ho := W.weak_odd d i
  rw [hc] at he ho
  have hz : (View.spectrum K W.poly d false true).eval (W.atNode d i) = 0 := by
    have hh := W.atNode_zero d i
    dsimp only at hh
    rw [hc] at hh
    exact hh
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hz
  exact ⟨he,ho,hz⟩

/-- The full three-pair argument applied to a physical ordered witness. -/
theorem no_three_pairs (a b u v x y w : Fin W.chart.rows) :
    ¬ Chord.Pattern W.chart W.left W.right d a b u v x y w := by
  rintro ⟨hstart,hab,hbu,huv,hvx,hxy,hyw,ca,cb,cu,cv,cx,cy,cw,sb,su,sv,sx,sy,sw⟩
  let f := W.atNode d
  let S := View.spectrum K W.poly d true true
  let P := ev d (evenAxis W.poly)
  let Q := od d (oddAxis W.poly)
  have hm : StrictMono f := W.atNode_mono d
  have h₂ : W.band d 2 true < f v := by
    have h := W.band_cmp d v 2
    dsimp only at h
    rw [cv,sv] at h
    exact h.1.mpr (by decide)
  have h₄ : f y < W.band d 4 false := by
    have h := W.band_cmp d y 4
    dsimp only at h
    rw [cy,sy] at h
    exact h.2.mpr (by decide)
  obtain ⟨c₁,c₂,c₃,hbc,hcu,hyc,hcap,hcc,hcw,h₁,h₂',h₃⟩ := W.odd_layout d cb cu cy cw
  have horder : Chord.Order W d (f u) (f v) (f x) (f y) (f w) c₁ c₂ c₃ := by
    refine ⟨hm huv,hm hvx,hm hxy,?_,h₂,?_,?_,?_,h₄,hcu,hyc,hcap,hcc,hcw⟩
    · have h := W.band_cmp d b 0
      dsimp only at h
      rw [cb,sb] at h
      exact lt_trans (h.1.mpr (by decide)) (hm hbu)
    · have h := W.band_cmp d x 2
      dsimp only at h
      rw [cx,sx] at h
      exact h.2.mpr (by decide)
    · have h := W.band_cmp d y 3
      dsimp only at h
      rw [cy,sy] at h
      exact h.1.mpr (by decide)
    · have h := W.band_cmp d w 4
      dsimp only at h
      rw [cw] at h
      exact h.1.mpr sw
  have hx : 0 < (E K d true).eval (f x) := W.even_middle d true (h₂.trans (hm hvx))
    ((hm hxy).trans (h₄.trans (W.band_lt d (by decide))))
  have hx' : (H K d true).eval (f x) < 0 := by
    have h := W.actual_odd d x
    rw [cx,sx] at h
    exact h
  have hy' : 0 < (H K d true).eval (f y) := by
    have h := W.actual_odd d y
    rw [cy,sy] at h
    exact h
  have he (t : ℝ) : S.eval t =
      P.eval t * (E K d true).eval t + t * Q.eval t * (H K d true).eval t := by
    simp only [S,View.spectrum,P,Q,eval_add,eval_mul,eval_X]
  have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  obtain ⟨hp,hqx,ex⟩ := W.third_cell d x cx
  obtain ⟨_,hqy,ey⟩ := W.third_cell d y cy
  obtain ⟨hpos,hdesc⟩ := Chord.descent horder hd h₁ h₂' h₃ (W.atNode_pos d x)
    ex ey he (W.spectrum_nonneg _ _ _ _ (W.atNode_pos d y)) hp hx hqx hqy hx' hy'
  apply W.no_paid d hab huv ca cb cu cv sb su sv
  have hdeg : S.natDegree ≤ 8 := (Nat.le_add_right _ _).trans (W.spectrum_degree d true true)
  exact Chord.paid (W.ray d true true hstart) hdeg (W.atNode_pos d a) (hm hab)
    (hm hbu) (hm huv) (hm hvx) (hm hxy) (hm hyw) (W.upper_zero_at d u (Or.inl cu))
    (W.upper_zero_at d v (Or.inl cv)) (W.upper_zero_at d w (Or.inr cw)) hpos hdesc

end Witness
end SPR.N8
