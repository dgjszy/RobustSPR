import SPR.N8.Five.Actual
import SPR.N8.ThreePairs.Comparison

/-!
# The upper-even lower-odd equations on the first chord
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Chord View

private theorem neg (P : ℝ[X]) (a b : ℝ) : ratio a b (-P) = ratio a b P := by
  simp [ratio]

theorem raw {K : Box 8} {W : Witness K} {o : Bool} {a b : Fin W.chart.rows}
    (ca : cell W.chart W.left W.right o a = 1)
    (cb : cell W.chart W.left W.right o b = 1)
    (sa : source W.chart W.left W.right o a = 0)
    (sb : source W.chart W.left W.right o b = 2)
    (ha : (E K o false).eval (W.atNode o a) < 0) :
    let x := W.atNode o a
    let y := W.atNode o b
    let Q := od o (oddAxis W.poly)
    let S := View.spectrum K W.poly o false false
    ratio x y S * ratio x y (E K o true) <
      y / x * (ratio x y Q * ratio x y (H K o false) * ratio x y (E K o false)) := by
  let P := ev o (evenAxis W.poly)
  let Q := od o (oddAxis W.poly)
  let S := View.spectrum K W.poly o false false
  have hv := W.weak_even o a
  have h₁ := W.actual_odd o a
  have h₂ := W.actual_odd o b
  rw [ca] at hv
  rw [ca,sa] at h₁
  rw [cb,sb] at h₂
  obtain ⟨qa,ea,_⟩ := W.first_row o a ca
  obtain ⟨qb,eb,_⟩ := W.first_row o b cb
  have hs (z : ℝ) : S.eval z =
      (-P).eval z*(-E K o false).eval z+z*(-Q).eval z*(-H K o false).eval z := by
    simp [S,P,Q,View.spectrum]
  have hh := Chord.compare (A := -E K o true) (W.atNode_pos o a) (W.atNode_pos o b)
    (by simpa [P,Q] using ea) (by simpa [P,Q] using eb) (hs _) (hs _)
    (W.spectrum_nonneg _ _ _ _ (W.atNode_pos o b))
    (by rw [eval_neg]; exact neg_pos.mpr hv) (by rw [eval_neg]; exact neg_pos.mpr ha)
    (by rw [eval_neg]; exact neg_neg_of_pos qa) (by rw [eval_neg]; exact neg_neg_of_pos qb)
    (by rw [eval_neg]; exact neg_neg_of_pos h₁) (by rw [eval_neg]; exact neg_pos.mpr h₂)
  simpa only [neg] using hh.2.2

end
end SPR.N8.Head11
