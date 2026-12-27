import SPR.N8.Bridge115.Price

/-!
# Both initial weak roots give strict distance inequalities
-/

namespace SPR.N8.Bridge115

noncomputable section

open Polynomial Five

namespace Data

variable (D : Data)

theorem two : D.u < 2 := by
  obtain ⟨Q⟩ := D.reduce
  have h : 0 < (2-D.u) * D.u := by linarith only [Q.bracket.1,D.wp]
  exact sub_pos.mp (pos_of_mul_pos_left h D.up.le)

theorem distances {t : ℝ} (ht : D.τ < t) (hx : t < D.x)
    (hz : D.X t = 0) (he : D.E D.τ ≤ D.E t) :
    (D.a-D.τ)*(D.b-D.τ) < 2*((D.a-t)*(D.b-t)) := by
  have hh := he.trans_lt (Reduction.price ht hx hz)
  rw [← D.at_start] at hh
  let f := fun y => D.u * ((D.m-y)*(D.θ-y))
  have hf (y : ℝ) : D.R y = ((D.a-y)*(D.b-y))*f y := by
    rw [R, D.line, U]
    unfold f
    ring
  have hm := hx.trans D.xm
  have hθ := hx.trans D.xθ
  have ft : 0 < f t := mul_pos D.up (mul_pos (sub_pos.mpr hm) (sub_pos.mpr hθ))
  have hft : f t < f D.τ := mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_right (sub_lt_sub_left ht D.m) (sub_pos.mpr hθ)).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left ht D.θ) (sub_pos.mpr D.τm))) D.up
  rw [hf, hf, ← mul_assoc 2] at hh
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hft
    (mul_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.τb))).trans hh) ft.le

theorem half {r : ℝ} (hr : D.τ < r) (ha : r < D.a) (hz : D.X r = 0)
    (he : D.E D.τ ≤ D.E r) : 2*(r-D.τ) < D.a-D.τ := by
  have hh := D.distances hr (ha.trans (D.ab.trans D.bx)) hz he
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr D.τb).le
  linarith only [hh, mul_pos (sub_pos.mpr ha) (sub_pos.mpr hr)]

end Data

end
end SPR.N8.Bridge115
