import SPR.N9.Quartet.Slope
import SPR.N9.Quartet.Cost

/-!
# The distance budget holds with the actual two poles
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)

theorem large_step (L : Frame) [L.Active] : 1 < L.p - L.v := by linarith only [L.step,L.vm]

theorem convert_pole {a : ℝ} (h : L.p < a) :
    (1 / (a - L.p)) / (1 + (L.p - L.v) * (1 / (a - L.p))) = 1 / (a - L.v) := by
  have ha := sub_pos.mpr h
  have hb := sub_pos.mpr (L.vp.trans h)
  have hc := sub_pos.mpr L.vp
  field_simp
  ring

theorem pair : Pair (L.p - L.v) I.cost I.q I.j I.g₀ := by
  refine ⟨large_step L,I.cost_pos,I.qp,I.jp,I.gpos,?_⟩
  rw [j,q,convert_pole I.pW,convert_pole I.pZ]
  exact (mul_lt_mul_of_pos_right I.entry I.increase_ratio).trans I.front

theorem strong :
    I.g₀ * (1 + (L.p - L.v) * I.j) ^ 2 * (1 + (L.p - L.v) * I.q) ^ 2 +
      I.q + I.j + 2 * (L.p - L.v) * I.q * I.j < I.cost := by
  linarith only [I.pair.sharp,mul_pos (mul_pos (mul_pos
    (sq_pos_of_pos (sub_pos.mpr L.vp)) I.qp) I.jp) I.cost_pos]

theorem small (h : I.cost < 2 * I.q) : 4 * (L.p - L.v) * I.j < 1 :=
  I.pair.small h

end Plot

end
end SPR.N9.Quartet

