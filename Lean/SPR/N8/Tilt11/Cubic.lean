import SPR.N8.Tilt11.Capacity

/-!
# A uniform cubic bound for the lost slope
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

omit D in
theorem cubic {x : ℝ} (hx : 0 ≤ x) (hh : 2 * x ≤ 1) :
    16 * (x ^ 2 / (1 + x) + x / 4) * (1 - 2 * x) ≤ 1 := by
  have hc : 0 ≤ 40 * x ^ 3 - 12 * x ^ 2 - 3 * x + 1 := by
    rcases le_total x (1 / 4) with h|h
    · have he : 0 ≤ 1 - 4 * x := by linarith
      have hf : 0 ≤ 4 * x := by positivity
      linarith only [show 0 ≤ 64 * (1 - 4 * x) ^ 3 + 144 * (4 * x) * (1 - 4 * x) ^ 2+
          48 * (4 * x) ^ 2 * (1 - 4 * x) + 8 * (4 * x) ^ 3 by positivity]
    · have he : 0 ≤ 2 - 4 * x := by linarith
      have hf : 0 ≤ 4 * x - 1 := by linarith
      linarith only [show 0 ≤ 8 * (2 - 4 * x) ^ 3 + 48 * (4 * x - 1) ^ 2 * (2 - 4 * x)+
          96 * (4 * x - 1) ^ 3 by positivity]
  field_simp
  linarith only [hc]

theorem κ_early : 4 * R.n * R.κ ≤ (R.n + R.q) * (R.n - R.i) := by
  have hc : R.C < R.q := by unfold Frame.C;linarith only [D.H.dq]
  have hz : R.z < R.n - R.i := sub_lt_sub_left D.H.i1 _
  have ha : R.κ ≤ (R.n - R.i) * R.q / (R.n + R.q) := by
    rw [Frame.κ, div_le_div_iff₀ (add_pos D.H.np D.H.Cp) (add_pos D.H.np D.H.qp)]
    linarith only [mul_pos (mul_pos D.H.zp (sub_pos.mpr hc)) D.H.np,
      mul_pos (mul_pos (sub_pos.mpr hz) D.H.qp) (add_pos D.H.np D.H.Cp)]
  have he := (le_div_iff₀ (add_pos D.H.np D.H.qp)).mp ha
  apply le_of_mul_le_mul_right _ (add_pos D.H.np D.H.qp)
  linarith only [mul_le_mul_of_nonneg_left he D.H.np.le,
    mul_nonneg (sub_pos.mpr D.gap_pos).le (sq_nonneg (R.q - R.n))]

end Tilt

end
end SPR.N8.Tail33
