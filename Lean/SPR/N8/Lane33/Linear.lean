import SPR.N8.Lane33.Weak

/-!
# Eliminating the last two charts by a linear lower bound
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Ticket

variable {B : Scene} {r : Input ℝ} {g : ℝ} (T : Ticket B r)
  (e : r.G = g * r.H) (C : B.Clash g)

include T e C

theorem linear (hb : r.b = 1) (h : r.linear.Good) : False := by
  have h₁ := h.2.2
  simp only [Input.linear, sub_zero, mul_zero, Real.sqrt_zero] at h₁
  rw [mul_assoc r.n (_ - _) (_ + _), T.mass e hb C.gp, T.Fscale e, T.Tscale e,
    T.n, T.U, T.t, T.L, T.z, T.den, T.K,
    T.F, hb, one_mul, e] at h₁
  have hz := T.valid.zp
  have hn := T.valid.np
  have hd := T.valid.dp
  have ht := T.valid.tp
  have hu := T.valid.Up
  have hl := T.valid.lp
  have hm := T.valid.denp
  have hg := C.gp
  have hH := T.hp
  have h₂ := Scene.weak T.valid C
  rw [Scene.I, Scene.j] at h₂
  field_simp at h₂
  have h₃ := mul_lt_mul_of_pos_right h₂
    (show 0 < B.n * r.H ^ 3 * (B.L + g) by positivity)
  linarith only [h₁, h₃]

end Ticket

end
end SPR.N8.Lane33
