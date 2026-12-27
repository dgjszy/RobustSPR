import SPR.N8.Bridge112.Read
import SPR.N8.Bridge112.Slope

/-!
# The three genuine readings share the same scale and odd width
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

open General General.RadiusBound View Lower44

variable {K : Box 8} {W : Witness K} {e : Bool}
    {t a b u v x y m p : Fin W.chart.rows}
    (R : W.Regular) (h : Pattern W.chart W.left W.right e t a b u v x y m p)
    (N : Normal W false (place R h.2))

theorem first (z : ℝ) :
    (View.spectrum K W.poly false true false).eval z = Five.scale W false *
      ((pos R h N).E z - (pos R h N).T z * (pos R h N).H z) := by
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,N.axis,
    (amplitudes R h.2).2.2.2 z,← N.lead,value W,read_e,read_h,read_t]
  linear_combination Five.scale W false * (place R h.2).X z * trueE W false true z *
    (lead R h N)

theorem last (z : ℝ) :
    (View.spectrum K W.poly false true true).eval z = Five.scale W false *
      ((pos R h N).E z - (pos R h N).T z *
      ((pos R h N).H z + N.γ * (D K false).eval z)) := by
  rw [View.spectrum_gap,first R h N,N.axis,read_t]
  ring

def data : Data := by
  let L := pos R h N
  refine ⟨L,fun z => N.γ*(D K false).eval z,N.γ*(D K false).derivative.eval L.w,
    ((D K false).hasDerivAt L.w).const_mul _,?_,?_,?_,?_,?_⟩
  · apply mul_nonneg N.gp.le
    have he := (W.odd_width false).slope_nonneg L.wp
    have hd := (W.odd_width false).pos _ L.wp
    simpa only [zero_mul] using (le_div_iff₀ hd).mp he
  · have hh := W.atNode_zero false a
    dsimp only at hh
    rw [h.1.2.2.2.2.2.2.2.1] at hh
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ((first R h N L.a).symm.trans hh)).resolve_left N.sp.ne'
  · have hh := W.atNode_zero false b
    dsimp only at hh
    rw [h.1.2.2.2.2.2.2.2.2.1] at hh
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((first R h N L.b).symm.trans hh)).resolve_left N.sp.ne'
  · have hh := W.atNode_zero false u
    dsimp only at hh
    rw [h.2.2.2.2.2.2.2.2.1] at hh
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((last R h N L.w).symm.trans hh)).resolve_left N.sp.ne'
  · intro z hz
    have hn := W.spectrum_nonneg false true true z hz
    rw [last R h N] at hn
    exact nonneg_of_mul_nonneg_right hn N.sp

/-- Both estimates hold before rescaling the interval. -/
theorem early :
    let P := data R h N
    P.gain P.b * ((P.w - P.b) / (P.w - P.a)) < (P.c - P.b) / (P.c - P.a) ∧
    (P.w - P.η) * (P.c - P.a) * P.gain P.w / ((P.w - P.c) * (P.w - P.a)) < P.alpha :=
  ⟨(data R h N).chord,(data R h N).toll.trans (data R h N).slope_cost⟩

end
end SPR.N8.Bridge112
