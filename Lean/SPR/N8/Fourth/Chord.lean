import SPR.N8.Fourth.Strict

/-!
# Unspent factors of the fourth cell chord
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open General General.RadiusBound View Middle Chord Horizontal

variable {K : Box 8} {W : Witness K} {o : Bool}
  {a b u v w y x z : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)
  (cx : cell W.chart W.left W.right o x = 4)
  (cz : cell W.chart W.left W.right o z = 4)
  (sx : source W.chart W.left W.right o x = 3)
  (sz : source W.chart W.left W.right o z = 5)

include R h cx cz sx sz

set_option maxHeartbeats 900000 in
-- Nine distance comparisons and cancellation on both full products.
theorem chord :
    let A := place R h
    let p := W.atNode o x
    let q := W.atNode o z
    let D := Chord.dist p q
    A.u < p ∧ p < q ∧ q < A.w ∧ D 0 * D A.α * D A.c * D A.u < D A.a ^ 2 * D A.b ^ 2 := by
  let A := place R h
  let p := W.atNode o x
  let q := W.atNode o z
  let B := W.band o
  let f := Chord.dist p q
  have hp := W.atNode_pos o x
  have hq := W.atNode_pos o z
  have dp : A.d < p := (R.compare o x 3).1.mpr (by rw [cx]; decide)
  have qw : q < A.w := ((R.compare o z 4).2.mpr (by rw [cz]; decide)).trans A.hw
  have px : p < B 3 false := by
    have e := W.band_cmp o x 3
    dsimp only at e
    rw [cx,sx] at e
    exact e.2.mpr (by decide)
  have zq : B 4 false < q := by
    have e := W.band_cmp o z 4
    dsimp only at e
    rw [cz,sz] at e
    exact e.1.mpr (by decide)
  have xz : B 3 false < B 4 false := W.band_lt o (by decide)
  have pq := px.trans (xz.trans zq)
  refine ⟨A.ud.trans dp,pq,qw,?_⟩
  have f₁ := left pq (show B 0 false ≤ B 1 false from (W.band_lt o (by decide)).le)
    (lt_trans (W.band_lt o (by decide)) (A.βd.trans dp))
  have f₂ := left pq (show B 2 false ≤ A.d from R.band_le _ _ rfl) dp
  have f₃ := inside px xz.le zq
  have f₄ := (dist_small pq (lt_trans (qw.trans A.wδ)
    (show A.δ < B 6 false from W.band_lt o (by decide)))).2.le
  have f₅ := right pq qw A.wg.le
  have f₆ := right pq qw (show A.w ≤ B 5 false from
    (A.wg.trans (W.band_lt o (by decide))).le)
  have f₇ := right pq (qw.trans A.wy) A.yδ.le
  have f₈ := right pq (qw.trans A.wy) A.yj.le
  have f₉ := left pq (A.ui.trans A.iβ).le (A.βd.trans dp)
  have h₁ := dist_small pq qw
  have h₂ := dist_small pq (qw.trans A.wy)
  have h₃ : 0 < ratio p q (E K o false) := by
    have ht (i : Fin W.chart.rows) (ci : cell W.chart W.left W.right o i = 4)
        (si : source W.chart W.left W.right o i = 3 ∨ source W.chart W.left W.right o i = 5) :
        (E K o false).eval (W.atNode o i) ≠ 0 := by
      obtain ⟨tp,_,ep⟩ := W.fourth_row o i ci
      intro ez
      rw [ez,mul_zero,zero_add] at ep
      have eg := W.actual_odd o i
      rcases si with si|si <;> rw [ci,si] at eg
      · exact (mul_neg_of_pos_of_neg (mul_pos (W.atNode_pos _ _) tp) eg).ne ep
      · exact (mul_pos (mul_pos (W.atNode_pos _ _) tp) eg).ne' ep
    exact div_pos (abs_pos.mpr (ht z cz (.inr sz))) (abs_pos.mpr (ht x cx (.inl sx)))
  have hs := strict R h cx cz sx sz
  dsimp only at hs
  obtain ⟨P,hP,_⟩ := physical R h
  have hh : ratio p q (View.spectrum K W.poly o true false) =
      f A.a^2*f A.b^2*f A.w^2*f A.y^2 := by
    have hk := P.positive
    simp only [ratio,P.square,hP,Horizontal.sq,abs_mul,abs_pow,abs_of_pos hk,f,Chord.dist,
      div_pow,← div_mul_div_comm,abs_sub_comm p,abs_sub_comm q]
    rw [div_self hk.ne',one_mul]
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (sq_pos_of_pos h₁.1)
    (sq_pos_of_pos h₂.1)) h₃).le
  rw [hh] at hs
  refine lt_of_le_of_lt ?_ (hs.trans_eq (by ring))
  have ht : od o (oddAxis W.poly) ≠ 0 := by
    have h₀ := (W.fourth_row o x cx).1
    intro ez
    simp [ez] at h₀
  have h₄ : f 0 = q/p := by
    unfold f Chord.dist
    rw [sub_zero,sub_zero,abs_of_pos hq,abs_of_pos hp]
  have hm : f (B 0 false)*f (B 2 false)*f (B 4 false)*f (B 6 false)*
      f A.w*f A.w*f A.y*f A.y*f A.u*(f 0*f A.α*f A.c) ≤
      f (B 1 false)*f A.d*f (B 3 false)*1*f A.g*f (B 5 false)*
        f A.δ*f A.j*f A.β*(f 0*f A.α*f A.c) := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  rw [h₄] at hm
  rw [ratio_triple ht (od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _)))
    A.cd (A.dy.trans A.yj) (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) (R.root_odd _ _ rfl),
    W.ratio_even,W.ratio_even,W.ratio_odd]
  dsimp only [f,A,p,q,B,place] at hm ⊢
  rw [show Chord.dist (W.atNode o x) (W.atNode o z) 0 = _ from h₄]
  convert hm using 1 <;> ring

end
end SPR.N8.Fourth
