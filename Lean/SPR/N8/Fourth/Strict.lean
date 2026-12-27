import SPR.N8.Horizontal.Physical

/-!
# Strict gain in the fourth cell

The lower odd value changes sign. Compare the upper-even spectrum with
the bare even product on both sides before cancelling the contact terms.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open General General.RadiusBound View Middle Chord Horizontal

variable {K : Box 8} {W : Witness K} {o : Bool}
  {a b u v w y x z : Fin W.chart.rows}

theorem strict (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)
    (cx : cell W.chart W.left W.right o x = 4)
    (cz : cell W.chart W.left W.right o z = 4)
    (sx : source W.chart W.left W.right o x = 3)
    (sz : source W.chart W.left W.right o z = 5) :
    let p := W.atNode o x
    let q := W.atNode o z
    let T := od o (oddAxis W.poly)
    ratio p q T * ratio p q (H K o false) * (q / p) * ratio p q (E K o true) <
      ratio p q (View.spectrum K W.poly o true false) * ratio p q (E K o false) := by
  let p := W.atNode o x
  let q := W.atNode o z
  let A := place R h
  let X₀ := ev o (evenAxis W.poly)
  let T := od o (oddAxis W.poly)
  let S := View.spectrum K W.poly o true false
  let F := E K o true
  let G := H K o false
  have pp := W.atNode_pos o x
  have qp := W.atNode_pos o z
  have xp : 0 < X₀.eval p := by
    have he := W.weak_even o x
    rw [cx] at he
    exact he
  have xq : 0 < X₀.eval q := by
    have he := W.weak_even o z
    rw [cz] at he
    exact he
  have gp : G.eval p < 0 := by
    have he := W.actual_odd o x
    rw [cx,sx] at he
    exact he
  have gq : 0 < G.eval q := by
    have he := W.actual_odd o z
    rw [cz,sz] at he
    exact he
  have dp : A.d < p := (R.compare o x 3).1.mpr (by rw [cx]; decide)
  have qh : q < A.h := (R.compare o z 4).2.mpr (by rw [cz]; decide)
  have ph : p < A.h := (R.compare o x 4).2.mpr (by rw [cx]; decide)
  have fp : 0 < F.eval p := W.even_middle o true (A.βd.trans dp) (ph.trans (A.hw.trans A.wg))
  obtain ⟨tp,_,ep⟩ := W.fourth_row o x cx
  obtain ⟨tq,_,eq⟩ := W.fourth_row o z cz
  have fs : 0 < ratio p q (E K o false) := by
    apply div_pos <;> apply abs_pos.mpr
    · intro h₁
      rw [h₁,mul_zero,zero_add] at eq
      exact (mul_pos (mul_pos qp tq) gq).ne' eq
    · intro h₁
      rw [h₁,mul_zero,zero_add] at ep
      exact (mul_neg_of_pos_of_neg (mul_pos pp tp) gp).ne ep
  have es (t) : S.eval t = X₀.eval t*F.eval t+t*T.eval t*G.eval t := by
    simp only [S,View.spectrum,eval_add,eval_mul,eval_X,X₀,F,T,G]
  have h₁ : S.eval p < X₀.eval p*F.eval p := by
    rw [es]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (mul_pos pp tp) gp)
  have h₂ : X₀.eval q*F.eval q < S.eval q := by
    rw [es]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos qp tq) gq)
  have hp : 0 < S.eval p := by
    have hd := W.even_difference o false p
    have hz : (View.spectrum K W.poly o false false).eval p = 0 := by
      simp only [View.spectrum,eval_add,eval_mul,eval_X]
      exact ep
    change 0 < (View.spectrum K W.poly o true false).eval p
    rw [← hd,hz,zero_add]
    exact mul_pos xp ((W.even_width o).pos _ pp)
  have xfq : 0 < X₀.eval q*F.eval q := mul_pos xq (W.even_middle o true
    (A.βd.trans ((R.compare o z 3).1.mpr (by rw [cz]; decide))) (qh.trans (A.hw.trans A.wg)))
  have hr : ratio p q X₀ * ratio p q F < ratio p q S := by
    rw [← ratio_mul,ratio,ratio,eval_mul,eval_mul,abs_of_pos (mul_pos xp fp),
      abs_of_pos hp,abs_of_pos xfq,div_lt_div_iff₀ (mul_pos xp fp) hp]
    exact (mul_lt_mul_of_pos_right h₂ hp).trans
      ((mul_lt_mul_of_pos_left h₁ (xfq.trans h₂)).trans_le
        (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_pos xp fp).le))
  dsimp only
  have he := ratio_cancel pp qp ep eq
  change ratio p q X₀ * _ = _ at he
  convert mul_lt_mul_of_pos_right hr fs using 1
  rw [mul_right_comm (ratio p q X₀),he]
  ring

end
end SPR.N8.Fourth
