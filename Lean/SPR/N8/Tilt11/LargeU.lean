import SPR.N8.Tilt11.Half

/-!
# A separate estimate near the right endpoint of the normalized axis
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem odd_share (hc : R.C ≤ 4 / 5) (hu : 3 / 4 ≤ R.U₀) :
    R.D * (R.n - R.i) * D.L ≤ R.C / 20 := by
  have ha : R.n * (1 - R.U₀) ≤ 2 / 5 := by
    have he := mul_le_mul_of_nonneg_right hc D.H.Upos.le
    rw [D.H.C_U] at he
    linarith only [mul_le_mul_of_nonneg_right he (sub_pos.mpr D.H.U1).le,
      mul_nonneg (sub_nonneg.mpr hu) D.H.Upos.le, hu, congrArg (· * (1 - R.U₀)) R.n_eq]
  have he : R.D * R.n ≤ R.C * 2 / 5 := by
    rw [D_eq, ← D.H.C_U]
    linarith only [mul_le_mul_of_nonneg_left ha D.H.Cp.le]
  have hp : (R.n - R.i) * D.L ≤ R.n / 8 := by
    have hh := mul_lt_mul_of_pos_left D.L_small (sub_pos.mpr D.gap_pos)
    have hn := D.H.np
    field_simp at hh
    apply le_of_mul_le_mul_left _ hn
    linarith only [hh, sq_nonneg (4 * (R.n - R.i) - R.n)]
  linarith only [he, mul_le_mul_of_nonneg_left hp D.H.Dp.le]

theorem even_share : R.κ / 2 * D.L ≤ R.C / 16 := by
  have hn := D.H.np
  have hz := D.H.zp
  have hc := D.H.Cp
  have he : D.L * R.n ≤ 1 - R.z := by
    have h := D.L_small
    field_simp at h
    unfold Frame.z
    linarith only [h, D.H.i1]
  have hs : 8 * R.z * D.L ≤ R.n + R.C := by
    apply le_of_mul_le_mul_left _ hn
    have hf := mul_pos hn (sub_pos.mpr D.H.zC)
    have hg : 8 * R.z * (1 - R.z) ≤ R.n * (R.n + R.z) := by
      rw [← R.n_eq]
      linarith only [sq_nonneg (4 * R.z - 1)]
    linarith only [mul_le_mul_of_nonneg_left he hz.le, hg, hf]
  rw [Frame.κ]
  field_simp
  linarith only [hs]

end Tilt

end
end SPR.N8.Tail33
