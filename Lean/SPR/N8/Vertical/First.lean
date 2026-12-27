import SPR.N8.Vertical.Width
import SPR.N8.Vertical.Physical

/-!
# The genuine early product after cancellation
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y)

open Chord Middle

def Early (A : Layout) (Q : ℝ[X]) :=
  let f := Chord.dist A.a A.b
  (A.b / A.a) ^ 2 * (f A.u * f A.v ^ 2) ≤ ratio A.a A.b Q

set_option maxHeartbeats 800000 in
-- The two products use seven separately ordered true roots.
theorem early : Early (place R h) (View.spectrum K W.poly true false true) := by
  let A := place R h
  let Q := od true (oddAxis W.poly)
  let f := Chord.dist A.a A.b
  have hh₀ := h
  obtain ⟨_,_,_,_,_,_,_,ca,cb,_,_,_,_,sa,sb,_,_,_,_⟩ := hh₀
  obtain ⟨_,qa,za,ea⟩ := W.second_row true a ca
  obtain ⟨_,qb,zb,eb⟩ := W.second_row true b cb
  have ha : 0 < (H K true true).eval A.a := by
    have hh := W.actual_odd true a
    rw [ca,sa] at hh
    exact hh
  have hb : (H K true true).eval A.b < 0 := by
    have hh := W.actual_odd true b
    rw [cb,sb] at hh
    exact hh
  obtain ⟨hf,ht⟩ := cancel A.ap A.ab (W.even_width true) (zero K) ea eb za zb
    ha.ne' hb.ne qa.ne qb.ne
  unfold Early
  dsimp only
  apply le_of_mul_le_mul_right _ hf
  refine le_trans ?_ ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hq : Q ≠ 0 := by intro hh; exact qa.ne (by change Q.eval A.a = 0; simp [hh])
  have f₁ := left A.ab A.li A.ia
  have f₂ := inside A.aα A.αm.le A.mb
  have f₃ := right A.ab (A.bu.trans (A.uv.trans A.vn)) A.nh
  have f₄ := right A.ab A.bu A.uβ.le
  have f₅ := right A.ab (A.bu.trans A.uv) A.vs.le
  have f₆ := right A.ab (A.bu.trans A.uv) (A.vw.trans A.wg).le
  have f₇ := (dist_small A.ab (A.bw.trans (A.wg.trans A.go'))).2.le
  have hf' : f A.l*f A.m*f A.n*f A.u*f A.v*f A.v*f A.o ≤
      f A.i*f A.α*f A.h*f A.β*f A.s*f A.g*1 := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  have hr := ratio_triple hq (od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _)))
    (R.root_mono true (by decide : (1 : Fin 7) < 3))
    (R.root_mono true (by decide : (3 : Fin 7) < 5))
    (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) A.a A.b
  rw [W.ratio_even,W.ratio_odd,hr]
  dsimp only [f,A,place] at hf' ⊢
  convert hf' using 1 <;> ring

end
end SPR.N8.Vertical
