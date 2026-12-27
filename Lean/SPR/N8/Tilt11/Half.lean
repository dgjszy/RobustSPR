import SPR.N8.Tilt11.Capacity

/-!
# Comparison with half of the total interval
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
omit D in
theorem D_eq : R.D = R.C - R.z := by
  unfold Frame.D Frame.C Frame.z
  ring

include D

theorem κ_D (hd : R.D ≤ 1 / 3) : R.κ ≤ R.z * (1 - R.D) := by
  rw [Frame.κ, div_le_iff₀ (add_pos D.H.np D.H.Cp), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ D.H.zp.le
  have h := mul_le_mul_of_nonneg_right hd (add_pos D.H.np D.H.Cp).le
  linarith only [h, D_eq (R := R), R.n_eq, hd, D.H.zp]

theorem κ_C (hd : 1 / 3 ≤ R.D) : R.κ ≤ R.C - R.n / 3 := by
  have he : 0 ≤ R.C - (R.z + 1 / 3) := by linarith only [D_eq (R := R), hd]
  have hf : 0 ≤ 3 * R.C + 2 * R.z + 3 := by linarith only [D.H.Cp, D.H.zp]
  rw [Frame.κ, div_le_iff₀ (add_pos D.H.np D.H.Cp), ← R.n_eq]
  linarith only [mul_nonneg he hf, sq_nonneg R.z, D.H.zp]

theorem M_half : 2 * D.M ≤ R.C := by
  rcases le_total R.D (1 / 3) with hd|hd
  · have hp := mul_lt_mul_of_pos_left D.gap_half D.H.Dp
    have hn := congrArg (R.D * ·) R.n_eq
    linarith only [hp, hn, D.M_D, D.κ_D hd, D_eq (R := R)]
  · linarith only [D.M_n, D.κ_C hd]

theorem B_eighth : 8 * R.B < R.C := by linarith only [D.B_small, D.M_half]

end Tilt

end
end SPR.N8.Tail33
