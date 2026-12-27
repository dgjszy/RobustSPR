import SPR.N8.Horizontal.Physical
import SPR.N8.Horizontal.Impossible

/-!
# Exclusion on any eight rows with physical cells 11223455
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)


theorem high {t : ℝ} (hn : (E K o false).eval t < 0) :
    (E K o true).leadingCoeff * upper (place R h) t < (ev o (evenWidth K)).eval t := by
  have hp : E K o true ≠ 0 := by
    have ht := E_zero W.stable o true
    intro he
    simp [he] at ht
  rw [← even_gap,eval_sub,(W.even_four o true).factor hp]
  have he : (E K o true).leadingCoeff*upper (place R h) t =
      (E K o true).leadingCoeff*(W.band o 0 true-t)*(W.band o 2 true-t)*
        (W.band o 4 true-t)*(W.band o 6 true-t) := by
    simp only [upper,place,mul_assoc]
  rw [he]
  linarith only [hn]

include h in
theorem forbidden (hl : R.root o 2 < W.band o 2 false)
    (hr : W.band o 4 false < R.root o 4) : False := by
  let A := place R h
  let B := W.band o
  have hk := W.even_four o false
  have he := E_zero W.stable o false
  have hf : E K o false ≠ 0 := by intro hz; simp [hz] at he
  have hp := (hk.top he (W.band_pos o 0 false)).1
  have h₁ : B 0 false < A.s :=
    lt_trans (W.band_lt o (by decide : rootIndex 0 false < rootIndex 1 true))
      ((A.iβ.trans A.βv).trans A.vs)
  have h₂ : A.h < B 6 false :=
    (A.hw.trans (A.wy.trans A.yδ)).trans (W.band_lt o (by decide))
  have hs : (E K o false).eval A.s < 0 := by
    rw [hk.factor hf]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr h₁)) (sub_pos.mpr hl))
      (sub_pos.mpr (hl.trans hk.sh))) (sub_pos.mpr (hl.trans (hk.sh.trans hk.hk)))
  have ht : (E K o false).eval A.h < 0 := by
    rw [hk.factor hf]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr ((hk.rs.trans hk.sh).trans hr)))
      (sub_neg.mpr (hk.sh.trans hr))) (sub_neg.mpr hr)) (sub_pos.mpr h₂)
  obtain ⟨P,hP,w,f⟩ := physical R h
  apply P.impossible
  all_goals rw [w,f]
  · rw [hP]
    exact high R h hs
  · rw [hP]
    exact high R h ht

include h in
theorem impossible {x z : Fin W.chart.rows}
    (cx : cell W.chart W.left W.right o x = 3)
    (cz : cell W.chart W.left W.right o z = 4)
    (sx : source W.chart W.left W.right o x = 2)
    (sz : source W.chart W.left W.right o z = 5) : False := by
  have hx := W.band_cmp o x 2
  have hz := W.band_cmp o z 4
  dsimp only at hx hz
  rw [cx,sx] at hx
  rw [cz,sz] at hz
  have H : W.Regular := ⟨h.1,h.2.1⟩
  exact forbidden H h
    (((H.compare o x 2).1.mpr (by rw [cx]; decide)).trans (hx.2.mpr (by decide)))
    ((hz.1.mpr (by decide)).trans ((H.compare o z 4).2.mpr (by rw [cz]; decide)))

end
end SPR.N8.Horizontal
