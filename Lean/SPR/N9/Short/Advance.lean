import SPR.N9.Short.Rates
import SPR.N9.Short.Terms

/-!
# The upper sheet forces strict growth even for a cubic residual
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable (L : Layout 5)


namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

open Pole

theorem start : Pole.value p L.y L.a < (L.u - L.a) * slope p L.y L.a :=
  Pole.start L.low.pos (L.ab.trans L.bu) (L.uv.trans (L.vx₅.trans L.xy₅)) L.yj
    (h.pos (L.one_pos L.low)) h.initial_rate

theorem left : 0 < Pole.value p L.y L.a :=
  div_pos (h.pos (L.one_pos L.low)) (poles_pos L.low.pos L.ay₅)

theorem rate : 0 < slope p L.y L.a :=
  pos_of_mul_pos_right (h.left.trans h.start) (sub_pos.mpr (L.ab.trans L.bu)).le

theorem large {e n r : ℝ} (H : Expansion p L.a L.y e n r) (hr : r < 0) :
    3 * L.c + (L.y - L.c) < L.j - L.c := by
  have hp : 0 < p.coeff 4 := by
    have hh := H.fourth
    rw [h.drop,mul_zero,add_zero] at hh
    exact hh.trans_gt (sub_pos.mpr (hr.trans (add_pos h.rate (H.ep (h.pos L.whole)))))
  have h₁ := H.third h.drop
  have h₂ := H.nn (h.pos L.y_pos).le L.low.pos L.ay₅
  have hm : 0 < L.charge 4 * (L.c + L.d + L.j - 2 * (L.a + L.b + L.x + L.y)) := by
    linarith only [h.seventh,h₁,h₂,L.charge_nn 3,h.left,mul_pos L.low.pos h.rate,
      mul_neg_of_pos_of_neg L.last.pos hr,mul_pos (sub_pos.mpr L.ordered_sum) hp]
  have hk := pos_of_mul_pos_right hm (L.charge_nn 4)
  linarith only [hk,L.low.pos,L.dy₅,L.ordered_sum,L.cu,L.uv]

theorem margin {e n r : ℝ} (H : Expansion p L.a L.y e n r) :
    0 < n + r * (L.y - L.c) := by
  apply H.margin L.low.pos L.ac L.cu L.uv L.vd (L.dh.trans L.hx) L.xy₅ L.yj
    (h.pos L.y_pos) (h.pos L.whole) (h.pos (L.one_pos L.low)) h.drop.ge L.A_pos
    _ h.initial_rate h.right_rate h.center_cost (h.large H)
  rw [h.drop,mul_zero,add_zero,h.top]
  exact (sub_le_self _ (L.charge_nn 4)).trans L.intercept_lt.le

theorem increase : Pole.value p L.y L.c < Pole.value p L.y L.d := by
  obtain ⟨e,n,r,H⟩ := Pole.expand (h.sheet.degree.trans (by decide)) L.low.pos L.ay₅
  exact H.increase L.low.pos L.ac L.cd L.dy₅ (h.pos L.y_pos) (h.pos L.whole)
    h.drop.ge h.rate (h.margin H)

end Residual

end
end SPR.N9.Short.Layout

