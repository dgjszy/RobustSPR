import SPR.N8.Central.Placement
import SPR.N8.Central.Readings

/-!
# Late chord with three unspent right factors

Use strict comparison of the lower and upper odd multipliers at
both contacts. The loss is strict before the weak comparisons of the
unselected roots.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View

variable {K : Box 8} (W : Witness K) {o : Bool} {a b u v x y : Fin W.chart.rows}

theorem last_bound (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y) :
    LateBound (place W R h) (View.spectrum K W.poly o false true) := by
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
  apply lt_of_mul_lt_mul_right _ hm.le
  refine ht.trans_le ?_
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
  have f₃ := right A.xy A.yh (show A.h ≤ B 5 false from R.le_band _ _ rfl)
  have f₄ := left A.xy A.iv.le A.vx
  have f₅ := left A.xy A.βv.le A.vx
  have hf : f (B 0 false)*f A.k*f A.h*f A.i*f A.β *
      (f A.r*f A.s*f A.ξ*f A.l*f A.N*f A.n) ≤
      f (B 1 false)*f (B 3 false)*f (B 5 false)*f A.v*f A.v *
        (f A.r*f A.s*f A.ξ*f A.l*f A.N*f A.n) := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  have T := R.four o
  rw [ratio_four hp T.degree T.rs T.sh T.hk T.first T.second T.third T.fourth,
    W.ratio_even,W.ratio_odd,W.ratio_odd]
  dsimp only [f,B,A,place] at hf ⊢
  convert hf using 1 <;> ring

end
end SPR.N8.Central
