import SPR.N8.Turn11.Scale

/-!
# The cost factor in the first two readings
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

def cost (_ : Tilt R) := R.f R.q * ((R.q - R.A) / (R.q - R.i))

theorem cost_pos : 0 < D.cost :=
  mul_pos D.H.fq (div_pos (sub_pos.mpr D.H.Aq) (sub_pos.mpr D.H.iq))

theorem cost_eq : D.cost = 1 + (R.B + R.T / (R.q + R.τ)) / (R.q - R.i) := by
  have ha := sub_pos.mpr D.H.Aq
  have hi := sub_pos.mpr D.H.iq
  unfold cost Frame.f
  field_simp
  ring

theorem T_limit : R.T ≤ R.B * (R.n - R.i) := by
  refine D.H.due_n.trans ?_
  rw [Frame.due, div_le_iff₀ (add_pos D.H.np (sub_pos.mpr D.H.iδ))]
  linarith only [mul_pos (mul_pos D.H.Bp (sub_pos.mpr D.gap_pos)) D.H.np]

theorem T_half : 2 * (R.T / (R.q + R.τ)) ≤ R.B := by
  rw [← mul_div_assoc, div_le_iff₀ (add_pos_of_pos_of_nonneg D.H.qp D.H.τp)]
  linarith only [D.T_limit, mul_lt_mul_of_pos_left
    (D.gap_half.trans (D.H.nq.trans_le (le_add_of_nonneg_right D.H.τp))) D.H.Bp]

theorem T_third (hc : R.C ≤ 4 / 5) : 3 * (R.T / (R.q + R.τ)) ≤ R.B := by
  have ha : R.δ - R.i ≤ 2 * R.n := by
    linarith only [R.δ_eq, D.H.ip, D.H.n1, hc]
  have he : 3 * R.T ≤ 2 * (R.B * (R.n - R.i)) := by
    have hh := D.H.due_n
    rw [Frame.due, le_div_iff₀ (add_pos D.H.np (sub_pos.mpr D.H.iδ))] at hh
    apply le_of_mul_le_mul_right _ (add_pos D.H.np (sub_pos.mpr D.H.iδ))
    linarith only [hh, mul_le_mul_of_nonneg_left ha (mul_pos D.H.Bp (sub_pos.mpr D.gap_pos)).le]
  rw [← mul_div_assoc, div_le_iff₀ (add_pos_of_pos_of_nonneg D.H.qp D.H.τp)]
  linarith only [he, mul_lt_mul_of_pos_left
    (D.gap_half.trans (D.H.nq.trans_le (le_add_of_nonneg_right D.H.τp))) D.H.Bp]

theorem B_limit : 8 * R.B ≤ R.w * (R.q - R.i) := by
  linarith only [D.B_eighth, D.wq, mul_lt_mul_of_pos_left D.H.i1 D.H.wp]

theorem cost_short (hc : R.C ≤ 4 / 5) : D.cost ≤ 1 + R.w / 6 := by
  rw [D.cost_eq, add_le_add_iff_left, div_le_iff₀ (sub_pos.mpr D.H.iq)]
  linarith only [D.T_third hc, D.B_limit]

theorem cost_long : D.cost ≤ 1 + 3 / 16 := by
  rw [D.cost_eq, add_le_add_iff_left, div_le_iff₀ (sub_pos.mpr D.H.iq)]
  linarith only [D.T_half, D.B_limit, mul_lt_mul_of_pos_right D.H.w1 (sub_pos.mpr D.H.iq)]

end Tilt

end
end SPR.N8.Tail33
