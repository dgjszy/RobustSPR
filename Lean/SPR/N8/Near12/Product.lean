import SPR.N8.Near12.Frame

/-!
# Common positive factors for the near comparison
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Tb : R.T - R.b₀ = R.N * (R.t - R.q) := by rw [H.T_eq, Frame.b₀, mul_sub]
theorem Tbp : 0 < R.T - R.b₀ := H.Tb.symm ▸ mul_pos H.Np (sub_pos.mpr H.qt)

theorem Tsum : R.T + R.b₀ = R.N * (R.t + R.q) := by rw [H.T_eq, Frame.b₀, mul_add]

theorem high_factor :
    R.I * (R.N + R.T) = R.N * (R.T + R.b₀) * (R.ω * (1 + R.t)) := by
  have ht := add_pos H.tp H.qp
  rw [H.I_eq, H.Tsum, H.T_eq, Frame.ω]
  field_simp

theorem f_eq : R.f = (1 + R.t - R.q) / (1 + R.t) := by
  have ht := add_pos one_pos H.tp
  rw [Frame.f]
  field_simp

theorem f_den : 0 < 1 + R.t - R.q := sub_pos.mpr (H.q1.trans (lt_add_of_pos_right _ H.tp))

omit H in
theorem slope_eq (a : ℝ) : 1 + (2 * a - 2) * R.N = R.slope a := by
  rw [Frame.slope, Frame.N]
  ring

variable {a : ℝ} (ha : 1 ≤ a) (hp : a ≤ R.p)
include ha

theorem nDp : 0 < R.nD a := by
  rw [H.nD_eq]
  exact mul_pos (mul_pos (by norm_num) (pow_pos H.Np _)) (H.denominator_pos ha)

theorem nZp : 0 < R.nZ a := by
  have h : 0 < R.N + R.T - R.b₀ := by linarith only [H.Np, H.Tbp]
  exact mul_pos (mul_pos (mul_pos h (H.Tsum.symm ▸ mul_pos H.Np (add_pos H.tp H.qp)))
    (mul_pos (by norm_num) (one_pos.trans_le ha))) H.Np

theorem nH_top : R.nH = R.nD a * R.top a := by
  rw [H.nD_eq, H.nH_eq, Frame.top, mul_assoc _ (R.denominator a), mul_div_cancel₀ _
    (H.denominator_pos ha).ne']

theorem nS_eq : R.nS a = R.N * R.nD a * R.capS (R.top a) := by
  rw [Frame.nS, H.T_eq, H.N1, H.nH_top ha, Frame.capS]
  ring

theorem nA_eq : R.nA a = R.nS a * R.nD a * (R.T - R.b₀) * R.R₀' (R.top a) := by
  have ht := sub_pos.mpr H.qt
  rw [Frame.nA, H.IX, H.ub_eq, H.nH_top ha, H.Tb, H.T_eq, Frame.R₀', Frame.capC]
  field_simp
  ring

include hp

theorem nSp : 0 < R.nS a := by
  rw [H.nS_eq ha]
  exact mul_pos (mul_pos H.Np (H.nDp ha)) (H.Sp.trans (H.capS_lt (H.cap_both ha hp)))

theorem nC_eq : R.nC a = R.nS a * R.nD a * R.scale (R.top a) := by
  have hs : 0 < R.capS (R.top a) := H.Sp.trans (H.capS_lt (H.cap_both ha hp))
  rw [Frame.nC, H.nH_top ha, H.nS_eq ha, H.ub_eq, Frame.scale]
  field_simp

end Valid

end
end SPR.N8.Head12
