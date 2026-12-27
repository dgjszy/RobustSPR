import SPR.N9.Hub.Early
import SPR.N9.Hub.Late
import SPR.N9.Hub.Axes
import SPR.N9.Pivot.Extract
import SPR.N9.Pivot.Order

/-!
# The physical roots and the third even value in the regular orientation
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Normal

variable {D : Data} (h : D.Valid)
  (a : Pin D 2 false) (b : Pin D 2 true) (u : Pin D 3 false)
  (v : Pin D 3 true) (x : Pin D 4 false) (y : Pin D 4 true)

def triple : Block :=
  ⟨project D,regular h,truncate a,truncate b,truncate u,truncate v,truncate x,truncate y⟩

include h a b u v x y in
theorem separation :
    (D.w 5-D.w 4)*(D.z false false 2-D.w 4) < (D.w 4-u.t)*(D.w 4-v.t) := by
  let B := triple h a b u v x y
  have ha : 0 < B.amp := mul_pos (h.lead false) (h.top false false)
  have hn : B.n < D.w 8 := h.after false false 3 8 (by decide) (by decide)
    (by decide) (by decide)
  have hl : B.N < B.l := h.after true true 2 7 (by decide) (by decide)
    (by decide) (by decide)
  have hp : B.l < D.w 8 := h.mono 7 8 (by decide) (by decide) (by decide)
  have ho : growth B.a B.b (B.D.P true) = step B.a B.b B.c + step B.a B.b B.d +
      step B.a B.b B.j + step B.a B.b (D.w 8) := a.weak_growth b h true
  have he : Pivot.Edges B.shape B.S := by
    refine ⟨B.early_pos B.low,B.early_pos B.high,B.late_pos B.late,
      B.late_pos B.last,?_,B.final_bound⟩
    have ht := B.first
    rw [ho,add_sub_cancel_left] at ht
    have hr := step_right B.shape.ab (B.shape.bx.trans (B.shape.xy.trans B.shape.yn)) hn
    exact (add_lt_add_right hr _).trans ht
  have hv := B.join ((D.P true).coeff 4) (fun t ↦ D.w 8-t) (by
    intro t
    change (D.P true).eval t = (D.P true).coeff 4 *
      ((D.w 2-t)*(D.w 4-t)*(D.w 6-t)) * (D.w 8-t)
    rw [h.weak_eval]
    change (D.P true).coeff 4 * ((t-D.w 2)*(t-D.w 4)*(t-D.w 6)*(t-D.w 8)) = _
    rw [← neg_sub (D.w 2) t,← neg_sub (D.w 4) t,← neg_sub (D.w 6) t,
      ← neg_sub (D.w 8) t,Block.two_fours]
    exact (mul_assoc _ _ _).symm)
  have hs : Sheet B.S 9 := h.sheet false true
  obtain ⟨p,hw⟩ := Pivot.extract B.shape hs ha B.zu B.zv
  have H : Pivot.Fifth B.shape B.S p B.amp
      ((D.P true).coeff 4 * B.H.coeff 4) (D.w 8) B.o :=
    ⟨hw,he,hv,hn,hp,B.no,mul_pos (h.lead true) (h.top true true)⟩
  exact H.separation hl

end
end SPR.N9.Hub

