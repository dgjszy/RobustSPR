import SPR.N8.Vertical.Physical
import SPR.N8.Vertical.Early

/-!
# Lower odd readings from two adjacent cells
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y)

variable {x z : Fin W.chart.rows}
  (cx : cell W.chart W.left W.right true x = 4)
  (cz : cell W.chart W.left W.right true z = 5)
  (sx : source W.chart W.left W.right true x = 3)
  (sz : source W.chart W.left W.right true z = 6)

include R h cx cz sx sz

theorem signs :
    let A := place R h
    (H K true false).eval A.s < 0 ∧ (H K true false).eval A.h < 0 := by
  let A := place R h
  let B := W.band true
  have h₁ : B 1 false < A.s := lt_trans (W.band_lt true (by decide))
    (A.αb.trans (A.bc.trans (A.cv.trans A.vs)))
  have h₂ : A.s < B 3 false := by
    have e := W.band_cmp true x 3
    dsimp only at e
    rw [cx,sx] at e
    exact ((R.compare true x 3).1.mpr (by rw [cx]; decide)).trans (e.2.mpr (by decide))
  have h₃ : B 5 false < A.h := by
    have e := W.band_cmp true z 5
    dsimp only at e
    rw [cz,sz] at e
    exact lt_trans (show B 5 false < W.atNode true z from e.1.mpr (by decide))
      ((R.compare true z 5).2.mpr (by rw [cz]; decide))
  have h₄ : B 3 false < B 5 false := W.band_lt true (by decide)
  have hp := neg_pos.mpr (H_top K true W.stable false)
  dsimp only
  rw [W.odd_factor,W.odd_factor]
  exact ⟨mul_neg_of_pos_of_neg hp (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (sub_neg.mpr h₁) (sub_pos.mpr h₂)) (sub_pos.mpr (h₂.trans h₄))),
    mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (h₁.trans (A.sd.trans A.dh))) (sub_neg.mpr (h₄.trans h₃))) (sub_neg.mpr h₃))⟩

/-- The physical hypotheses used below come from one common pair of sheets. -/
theorem readings :
    ∃ P : Sheets (View.spectrum K W.poly true true true)
      (View.spectrum K W.poly true false true),
      Early P.toLayout (View.spectrum K W.poly true false true) ∧
      P.q * upper P.toLayout P.s < P.D.eval P.s ∧
      P.q * upper P.toLayout P.h < P.D.eval P.h := by
  obtain ⟨P,hP,_,hD,hq⟩ := physical R h
  obtain ⟨hs,hh⟩ := signs R h cx cz sx sz
  have he (t : ℝ) (ht : (H K true false).eval t < 0) :
      P.q*upper (place R h) t < P.D.eval t := by
    rw [hD,hq,← eval_gap,W.odd_factor true true]
    have h₁ : (H K true true).eval t <
        (H K true true).eval t - (H K true false).eval t := by linarith only [ht]
    rw [W.odd_factor true true] at h₁
    exact h₁
  refine ⟨P,?_,?_,?_⟩
  · rw [hP]; exact early R h
  · change P.q * upper P.toLayout P.toLayout.s < P.D.eval P.toLayout.s
    rw [hP]; exact he _ hs
  · change P.q * upper P.toLayout P.toLayout.h < P.D.eval P.toLayout.h
    rw [hP]; exact he _ hh

end
end SPR.N8.Vertical
