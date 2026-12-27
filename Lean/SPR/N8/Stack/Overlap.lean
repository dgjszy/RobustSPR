import SPR.N8.Vertical.Witness

/-!
# An overlap with the reversed vertical pattern

The last lower odd root cannot lie on or before the third weak even
root when there is a second full pair in cell six.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound View Vertical

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Vertical.Pattern W.chart W.left W.right a b u v w y)
  {x : Fin W.chart.rows} (cx : cell W.chart W.left W.right true x = 4)
  (sx : source W.chart W.left W.right true x = 3)

include R h cx sx

theorem overlap : R.root true 4 < W.band true 5 false := by
  by_contra! he
  let A := place R h
  let B := W.band true
  have h₁ : B 1 false < A.s := lt_trans (W.band_lt true (by decide))
    (A.αb.trans (A.bc.trans (A.cv.trans A.vs)))
  have h₂ : A.s < B 3 false := by
    have e := W.band_cmp true x 3
    dsimp only at e
    rw [cx,sx] at e
    exact ((R.compare true x 3).1.mpr (by rw [cx]; decide)).trans (e.2.mpr (by decide))
  have h₃ : B 5 false < A.h :=
    lt_of_le_of_lt he (R.root_mono true (by decide : (4 : Fin 7) < 5))
  have h₄ : B 3 false < B 5 false := W.band_lt true (by decide)
  have hp := neg_pos.mpr (H_top K true W.stable false)
  have hs : (H K true false).eval A.s < 0 := by
    rw [W.odd_factor]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr h₁) (sub_pos.mpr h₂)) (sub_pos.mpr (h₂.trans h₄)))
  have hh : (H K true false).eval A.h < 0 := by
    rw [W.odd_factor]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (h₁.trans (A.sd.trans A.dh))) (sub_neg.mpr (h₄.trans h₃))) (sub_neg.mpr h₃))
  obtain ⟨P,hP,_,hD,hq⟩ := physical R h
  have he (t : ℝ) (ht : (H K true false).eval t < 0) :
      P.q*upper (place R h) t < P.D.eval t := by
    rw [hD,hq,← eval_gap,W.odd_factor true true]
    have h₁ : (H K true true).eval t <
        (H K true true).eval t - (H K true false).eval t := by linarith only [ht]
    rw [W.odd_factor true true] at h₁
    exact h₁
  have he' := early R h
  rw [← hP] at he'
  have hs' : P.q*upper P.toLayout P.s < P.D.eval P.s := by
    change P.q * upper P.toLayout P.toLayout.s < P.D.eval P.toLayout.s
    rw [hP]; exact he _ hs
  have hh' : P.q*upper P.toLayout P.h < P.D.eval P.h := by
    change P.q * upper P.toLayout P.toLayout.h < P.D.eval P.toLayout.h
    rw [hP]; exact he _ hh
  obtain ⟨F,hF⟩ := project P.toLayout
  obtain ⟨C,p⟩ := mapped (P := P) hF
  have hm := p.below he' hs' hh'
  let T := (p.data he' hs' hh').scale
  exact Vertical.Test.close ⟨T,p.hard he' hm,p.far hm,p.angle he' hm,
    p.early he' hm hs' hh',p.circle he' hm hs' hh' (div_pos T.wp (by norm_num))⟩


end
end SPR.N8.Stack
