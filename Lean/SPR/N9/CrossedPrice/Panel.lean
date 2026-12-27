import SPR.N9.CrossedPrice.Envelope

/-!
# Testing just the two extreme powers after translation

The estimate is affine in the original width. Its two endpoints here
are the constant and the fourth power about the first pin.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8

variable {W : ℝ[X]} {A B h r L I J z v x : ℝ}

theorem merge (hw : Middle.Width W) (hr : 0 < r) (hh : r < h)
    (hi : 0 < I) (hb : 2 ≤ B) (hl : 0 ≤ L)
    (hc : L ≤ J * A - I * B) (hd : L * r ^ 4 ≤ J * (A - 4) * h ^ 4) :
    L * W.eval r ≤ J * (A * W.eval h - h * W.derivative.eval h) -
      I * (B * W.eval 0 + h * W.derivative.eval 0) := by
  have he := panel hw hr hh hl hc hd
  have hf := mul_le_mul_of_nonneg_left (origin_cost hw (hr.trans hh) hb) hi.le
  unfold rest at he hf
  linarith only [he, hf]

theorem translate (hw : Middle.Width W) (hz : 0 < z) (hv : z < v) (hx : v < x)
    (hi : 0 < I) (hb : 2 ≤ B) (hl : 0 ≤ L)
    (hc : L ≤ J * A - I * B) (hd : L * (v - z) ^ 4 ≤ J * (A - 4) * (x - z) ^ 4) :
    L * W.eval v ≤ J * (A * W.eval x - (x - z) * W.derivative.eval x) -
      I * (B * W.eval z + (x - z) * W.derivative.eval z) := by
  have he := merge (Origin.moved_width hz hw) (sub_pos.mpr hv) (sub_lt_sub_right hx z)
    hi hb hl hc hd
  have ez := deriv_translate W z z
  rw [sub_self] at ez
  rw [Origin.moved, Origin.moved, deriv_translate, ez, taylor_eval, zero_add] at he
  exact he

end
end SPR.N9.CrossedPrice
