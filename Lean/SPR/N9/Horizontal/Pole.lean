import SPR.N9.Horizontal.Size
import SPR.N9.Pole.Limit

/-!
# The same two-pole margin on the regular quintic, with no splitting
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)

open Tilt

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

open Pole

theorem pole_start : Pole.value p L.y L.a < (L.u - L.a) * slope p L.y L.a :=
  Pole.start L.low.pos (L.ab.trans L.bu) (L.uv.trans (L.vx₅.trans L.xy₅)) L.yj
    (h.pos (L.one_pos L.low)) h.initial_rate

theorem pole_left : 0 < Pole.value p L.y L.a :=
  div_pos (h.pos (L.one_pos L.low)) (poles_pos L.low.pos L.ay₅)

theorem pole_rate : 0 < slope p L.y L.a :=
  pos_of_mul_pos_right (h.pole_left.trans h.pole_start) (sub_pos.mpr (L.ab.trans L.bu)).le

theorem charge_at_infty : p.coeff 4 + 2 * (L.c + L.y) * p.coeff 5 ≤ L.A := by
  have he := h.coefficients.2
  rw [h.coefficients.1]
  unfold extra at he
  have ht : 0 < (L.i-L.u) + (L.k-L.v) + (L.d-L.v) + (L.n-L.u) + (L.o-L.c) +
      (L.j-L.y) + (L.z-L.y) := by
    linarith only [L.ui,L.vk,L.vd,L.uv,L.vγ,L.γn,L.co,L.yj,L.cz₅]
  linarith only [he,mul_pos L.q_pos ht]

theorem far_read {e n r : ℝ} (H : Expansion p L.a L.y e n r) (hr : r < 0) :
    3 * L.c + (L.y - L.c) < L.j - L.c := by
  have hz := L.yj.trans L.cz₅
  have hh : At p L.a L.b L.u L.v L.x L.y L.lower L.intercept L.z := by
    have he := L.at_z
    rw [h.factor,L.lower_eval] at he
    simpa only [At,eval_mul,eval_pow,eval_sub,eval_X,eval_C] using he
  have hq := H.exterior L.low.pos L.ab L.bu L.uv L.vx₅ L.xy₅ hz L.ordered_sum (h.pos L.whole)
    (h.pos (L.one_pos L.low)) (h.pos L.y_pos) (h.coefficients.1.trans_gt L.q_pos).le
    h.pole_rate hr hh
  rw [h.coefficients.1] at hq
  have hp : 0 < (L.q-L.lower)*(L.c+L.d+L.j-2*(L.a+L.b+L.x+L.y)) := by
    have he := h.coefficients.2
    unfold intercept delta at hq
    unfold extra at he
    linarith only [he,hq,L.high_order]
  have ht := pos_of_mul_pos_right hp (sub_nonneg.mpr L.lower_le)
  have ha : 0 < L.a := L.low.pos
  linarith only [ht,ha,L.dy₅,L.ordered_sum,L.cu,L.uv]

theorem pole_margin {e n r : ℝ} (H : Expansion p L.a L.y e n r) :
    0 < n + r * (L.y - L.c) :=
  H.margin L.low.pos L.ac L.cu L.uv L.vd (L.dh.trans L.hx) L.xy₅ L.yj
    (h.pos L.y_pos) (h.pos L.whole) (h.pos (L.one_pos L.low))
    (h.coefficients.1.trans_gt L.q_pos).le L.A_pos h.charge_at_infty
    h.initial_rate h.right_rate h.center_cost (h.far_read H)

theorem pole_increase : Pole.value p L.y L.c < Pole.value p L.y L.d := by
  obtain ⟨e,n,r,H⟩ := Pole.expand h.sheet.degree L.low.pos L.ay₅
  exact H.increase L.low.pos L.ac L.cd L.dy₅ (h.pos L.y_pos) (h.pos L.whole)
    (h.coefficients.1.trans_gt L.q_pos).le h.pole_rate (h.pole_margin H)

end Residual


end
end SPR.N9.Crown.Layout


