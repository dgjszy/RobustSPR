import SPR.N8.Stack.Tail

/-!
# The two ratios before dropping the lower odd root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

theorem ratios : chord (place W R h) (W.band o 5 false) ∧
    sharp (place W R h) (View.spectrum K W.poly o false true) := by
  let A := place W R h
  let B := W.band o
  let P := ev o (evenAxis W.poly)
  let Q := od o (oddAxis W.poly)
  let S := View.spectrum K W.poly o false true
  let f := Chord.dist A.x A.y
  have hh₀ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cx,cy,_,_,_,_,sx,sy⟩ := hh₀
  obtain ⟨qx,px,ex⟩ := W.fourth_row o x cx
  obtain ⟨qy,py,ey⟩ := W.fourth_row o y cy
  have hx : (H K o false).eval A.x < 0 := by
    have hh := W.actual_odd o x
    rw [cx,sx] at hh
    exact hh
  have hy : 0 < (H K o false).eval A.y := by
    have hh := W.actual_odd o y
    rw [cy,sy] at hh
    exact hh
  have hp : P ≠ 0 := by
    intro he
    change P.eval A.y * _ + A.y * Q.eval A.y * _ = 0 at ey
    rw [he,eval_zero,zero_mul,zero_add] at ey
    exact (mul_pos (mul_pos (A.xp.trans A.xy) qy) hy).ne' ey
  have evalS (t : ℝ) :
      S.eval t = P.eval t * (E K o false).eval t + t * Q.eval t * (H K o true).eval t := by
    simp only [S,P,Q,View.spectrum,eval_add,eval_mul,eval_X]
  have hc : 0 < (H K o true).eval A.x :=
    W.odd_middle o true (A.βv.trans A.vx) (A.xy.trans A.yN)
  have ht := late_cancel A.xp (A.xp.trans A.xy) ex ey (evalS _) (evalS _)
    hx hy qx qy hc py
  have hm : 0 < ratio A.x A.y (H K o false) := div_pos (abs_pos.mpr hy.ne') (abs_pos.mpr hx.ne)
  have hc₀ : Q ≠ 0 := by intro hz; change 0 < Q.eval A.x at qx; simp [hz] at qx
  have hr := ratio_triple hc₀ (od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _)))
    (R.root_mono o (by decide : (1 : Fin 7) < 3)) (R.root_mono o (by decide : (3 : Fin 7) < 5))
    (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) A.x A.y
  have he := ratio_cancel A.xp (A.xp.trans A.xy) ex ey
  have hh : ratio A.x A.y S < A.y/A.x*(ratio A.x A.y Q*ratio A.x A.y (H K o true)) := by
    apply lt_of_mul_lt_mul_right _ hm.le
    refine ht.trans_eq ?_
    rw [he]
    ring
  rw [← Central.Data.at_zero A.xp A.xy,hr,W.ratio_odd] at hh
  have T := R.four o
  rw [ratio_four hp T.degree T.rs T.sh T.hk T.first T.second T.third T.fourth,
    W.ratio_even,W.ratio_odd,hr,← Central.Data.at_zero A.xp A.xy] at he
  have hx' := A.uv.trans A.vx
  have h₁ : B 0 false < B 1 false := W.band_lt o (by decide)
  have h₂ : B 1 false < A.i := W.band_lt o (by decide)
  have h₃ : B 3 false < A.k := W.band_lt o (by decide)
  have h₄ : A.x < B 3 false := by
    have he := W.band_cmp o x 3
    dsimp only at he
    rw [cx,sx] at he
    exact he.2.mpr (by decide)
  have f₁ := left A.xy h₁.le (h₂.trans (A.iv.trans A.vx))
  have f₂ := inside h₄ h₃.le A.ky
  have f₃ := left A.xy A.rc.le (A.ca.trans (A.ab.trans A.bx))
  have f₄ := left A.xy A.su.le hx'
  have f₅ := left A.xy (A.ξb.trans A.bu).le hx'
  have f₆ := left A.xy A.βv.le A.vx
  constructor
  · have h₅ : f (B 1 false)*f (B 3 false)*f A.c > 0 := by
      have hz : 0 < f (B 3 false) := div_pos (abs_pos.mpr (sub_ne_zero.mpr (h₃.trans A.ky).ne'))
        (abs_pos.mpr (sub_ne_zero.mpr h₄.ne))
      exact mul_pos (mul_pos (dist_pos (h₂.trans (A.iv.trans A.vx)) A.xy) hz)
        (dist_pos (A.ca.trans (A.ab.trans A.bx)) A.xy)
    apply le_of_mul_le_mul_left _ h₅
    have hv : f (B 0 false)*f A.k*f A.r*f A.s*(f A.h*f A.l*f A.i*f A.n) ≤
        f (B 1 false)*f (B 3 false)*f A.c*f A.u*(f A.h*f A.l*f A.i*f A.n) := by
      gcongr
      all_goals first | assumption | unfold f Chord.dist; positivity
    dsimp only [f,A,B,place] at he hv ⊢
    linarith only [he,hv]
  · have hv : f 0*f A.c*f A.d*f A.j*f A.ξ*f A.β*f A.N ≤
        f 0*f A.c*f A.d*f A.j*f A.u*f A.v*f A.N := by
      gcongr
      all_goals first | assumption | unfold f Chord.dist; positivity
    refine lt_of_lt_of_le ?_ hv
    dsimp only [f,A,B,place] at hh ⊢
    convert hh using 1
    ring

end
end SPR.N8.Stack
