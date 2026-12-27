import SPR.N9.FreeUnit.Links

/-!
# Joint endpoint bounds with no division by the length Q in their conclusions
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def J := (V.src.j - V.src.v) / (V.src.q - V.src.v)
def P := V.T / V.S

theorem Jp : 0 < V.J := div_pos (sub_pos.mpr V.src.vj) (sub_pos.mpr V.src.vq)
theorem Pp : 0 < V.P := div_pos V.tp V.sp
theorem Po : V.P < 1 := (div_lt_one V.sp).mpr V.ts

theorem P_eq : V.P = (V.src.p - V.src.v) / (V.src.q - V.src.v) := by
  change V.src.backPt V.src.q / V.src.backPt V.src.p = _
  have := V.src.lateUnit_pos
  have := sub_pos.mpr V.src.vq
  have := sub_pos.mpr V.src.vp
  unfold backPt
  field_simp

theorem JP : V.J < V.P := by
  rw [V.P_eq]
  exact div_lt_div_of_pos_right (sub_lt_sub_right V.src.jp _) (sub_pos.mpr V.src.vq)

theorem JS : V.J * V.S < V.T := (lt_div_iff₀ V.sp).mp V.JP

theorem TJ : V.T < V.J :=
  div_lt_div_of_pos_right (sub_lt_sub_right (V.src.ny.trans V.src.yj) _) (sub_pos.mpr V.src.vq)

theorem reflect : 11 * V.J < 5 + 6 * V.T := by
  have := sub_pos.mpr V.src.vq
  change 11 * ((V.src.j - V.src.v) / (V.src.q - V.src.v)) < 5 + 6 * V.src.backPt V.src.q
  unfold backPt lateUnit
  field_simp
  linarith only [V.src.reflected_gap,V.src.hn]

theorem narrow : V.Q < V.J * (1 + 2 * V.Q) := by
  have h : (V.src.q - V.src.j) ^ 2 <
      (V.src.j - V.src.z) * (V.src.j - V.src.x) := by
    simpa only [sub_sub_sub_cancel_right] using V.src.narrow_tail
  have hv := V.pos
  have hq := sub_pos.mpr V.src.vq
  have hx := sub_pos.mpr V.src.vx
  have hj := sub_pos.mpr (V.src.zv.trans V.src.vj)
  unfold Q J
  field_simp
  unfold unit
  linarith only [h,mul_pos hj hx]

theorem short_T : V.Q - 5 < V.T * (6 + 12 * V.Q) := by
  linarith only [V.narrow,mul_lt_mul_of_pos_right V.reflect (add_pos one_pos
    (mul_pos (by norm_num : (0:ℝ)<2) V.Qp))]

theorem short_S : V.Q * V.S < V.T * (1 + 2 * V.Q) := by
  have h := mul_lt_mul_of_pos_right V.JS (add_pos one_pos
    (mul_pos (by norm_num : (0:ℝ)<2) V.Qp))
  linarith only [h,mul_lt_mul_of_pos_right V.narrow V.sp]


end SPR.N9.FreeUnit.Chart
end
