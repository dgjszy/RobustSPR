import SPR.N8.Fourth.Gain

/-!
# The secant test from concavity of the log-width
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

variable {u v : ℝ}

def left (u v a : ℝ) := u*v/((u+a)*(v+a))
def right (u v a : ℝ) := u*v/((a-u)*(a-v))

theorem step_left {a : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) :
    u * v * (1 / (v + a) - 1 / (u + a)) = -(v - u) * left u v a := by
  unfold left
  field_simp
  ring

theorem step_right {a : ℝ} (hu : u < a) (hv : v < a) :
    u * v * (1 / (a - v) - 1 / (a - u)) = (v - u) * right u v a := by
  have := sub_pos.mpr hu
  have := sub_pos.mpr hv
  unfold right
  field_simp
  ring

namespace Window

variable (F : Window)

theorem diff :
    1 + right F.U F.V F.D <
      2 * left F.U F.V F.A + 2 * left F.U F.V F.B + 4 * right F.U F.V 1 := by
  have h := mul_le_mul_of_nonneg_left F.mono (mul_pos F.up F.vp).le
  have ha := step_left F.up F.vp F.ap.le
  have hb := step_left F.up F.vp F.bp.le
  have hc := step_left F.up F.vp (le_refl 0)
  simp only [add_zero,left,div_self (mul_pos F.up F.vp).ne'] at hc
  have hd := step_right F.ud F.vd
  have hw := step_right F.ut F.vt
  have hz := step_right (F.ut.trans F.tz) (F.vt.trans F.tz)
  have hj := step_right (F.ut.trans (F.tz.trans F.zj)) (F.vt.trans (F.tz.trans F.zj))
  have he : right F.U F.V F.Z ≤ right F.U F.V 1 := by
    have := sub_pos.mpr F.ut
    have := sub_pos.mpr F.vt
    have := mul_pos F.up F.vp
    unfold right
    have := sub_pos.mpr (F.ut.trans F.tz)
    gcongr <;> exact F.tz.le
  have hp : 0 < right F.U F.V F.J :=
    div_pos (mul_pos F.up F.vp) (mul_pos (sub_pos.mpr (F.ut.trans (F.tz.trans F.zj)))
      (sub_pos.mpr (F.vt.trans (F.tz.trans F.zj))))
  have hu := sub_pos.mpr F.uv
  apply lt_of_mul_lt_mul_left _ hu.le
  unfold value at h
  linear_combination h-2*ha-2*hb+hc-hd+2*hw+2*hz-hj+
    2*mul_le_mul_of_nonneg_left he hu.le+mul_pos hu hp

end Window

end
end SPR.N8.Fourth
