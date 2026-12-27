import SPR.N8.Lower44.Frame
import SPR.N8.Lower44.Actual
import SPR.N8.Lower44.Harmonic

/-!
# Sharp harmonic separation for every actual 01234466 subpattern
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open General General.RadiusBound TailPeak Five View

variable {K : Box 8} {W : Witness K} {o : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o true t a u v x y m p)

variable (N : Normal W o (place R h))

def roots : Roots (frame R h N) := by
  let B := W.band o
  refine ⟨B 0 false,B 2 false,B 4 false,B 6 false,B 1 false,B 3 false,B 5 false,
    gain R h N,mul_pos N.gp (neg_pos.mpr (H_top K o W.stable false)),W.band_pos _ _ _,
    W.band_lt o (by decide),W.band_lt o (by decide),?_,?_,W.band_lt o (by decide),
    ?_,W.band_lt o (by decide),lower R h N,endWidth R h N⟩
  all_goals
    have hv := W.band_cmp o v 2
    have hx := W.band_cmp o x 3
    have hy := W.band_cmp o y 4
    obtain ⟨_,_,_,_,_,_,_,_,cv,cx,cy,_,_,_,_,_,sv,sx,sy,_⟩ := h
    rw [cv,sv] at hv
    rw [cx,sx] at hx
    rw [cy,sy] at hy
  · exact hv.1.mpr (by decide)
  · exact hx.2.mpr (by decide)
  · exact hy.1.mpr (by decide)

/-- The harmonic mean of the two late roots controls the residual quadratic. -/
theorem sharp :
    let F := frame R h N
    2 * F.L.m * F.h * F.j < F.L.p * (F.h + F.j) :=
  (roots R h N).harmonic (chord R h N)

end
end SPR.N8.Lower44
