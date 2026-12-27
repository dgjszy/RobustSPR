import SPR.N5.FixedFirst.Shape

/-!
# A sharper correction bound for the lower physical corner

Here the two odd constants may differ. The loss from the interpolation
deficit is bounded by the shear itself, including its vanishing case.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

private theorem gap_GL (hg : 0 < K.G) :
    K.G * K.L ≤ (K.u - 2) * K.A * K.J - K.g := by
  have hu := sub_nonneg.mpr (show 2 ≤ K.u by linarith only [K.active hg])
  have hh : K.G ≤ (K.u - 2) * K.Y - 1 := by
    unfold G
    linarith only [sq_nonneg K.Y, K.hZ, mul_nonneg K.hY K.hZ, sq_nonneg K.Z]
  have h₁ := mul_le_mul_of_nonneg_right hh K.hL.le
  rw [sub_mul, mul_assoc, K.YL] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left K.y_le hu, K.L_eq, K.C_eq, K.hw,
    mul_nonneg K.he (add_pos K.xp zero_lt_one).le]

private theorem gap_g (hg : 0 < K.G) :
    K.G * K.z * K.g ≤ K.A * K.u * (K.g + K.u * K.A * K.J * K.Z) := by
  have hu := K.active hg
  have h₁ := K.gap_GL hg
  have h₂ : K.G * K.z ≤ K.u * K.A * K.J := by
    have hv := mul_le_mul_of_nonneg_right
      (show K.G * K.L ≤ (K.u - 2) * K.A * K.J by linarith only [h₁, K.hg]) K.zp.le
    have hl : (K.u - 2) * K.z ≤ K.u * K.L := by
      unfold L
      linarith only [K.ul, show K.L = K.z - 1 by rfl, K.hu]
    apply le_of_mul_le_mul_right _ K.hL
    linarith only [hv, mul_le_mul_of_nonneg_right hl (mul_nonneg K.Ap.le K.gain)]
  rcases le_total (K.u * K.A * K.J) K.L with h | h
  · have h₃ : K.G * K.z ≤ K.A * K.u := by
      have h₄ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (show 2 ≤ K.u by linarith))
      have h₅ : K.G ≤ 1 := by
        apply le_of_mul_le_mul_right _ K.hL
        linarith only [h, h₁, K.hg, mul_nonneg K.Ap.le K.gain]
      have h₆ : K.L - K.g = K.A * (K.u + 2) - K.p - 1 := by unfold L g u; ring
      have h₇ : K.G * K.L ≤ K.A * K.u - 1 := by
        apply le_of_mul_le_mul_right _ K.hu
        have h₈ := mul_le_mul_of_nonneg_right h₆.le K.hu.le
        linarith only [h₈, h₄, mul_le_mul_of_nonneg_right h₁ K.hu.le,
          K.L_big, K.hw, mul_pos K.hp K.hu]
      rw [show K.z = K.L + 1 by unfold L; ring]
      linarith only [h₇, h₅]
    linarith only [mul_le_mul_of_nonneg_right h₃ K.hg.le, mul_nonneg
      (mul_nonneg (sq_nonneg K.A) (sq_nonneg K.u)) (mul_nonneg K.gain K.hZ)]
  have h₃ : K.J * K.g ≤ K.u * K.A * K.J * K.Z := by
    linarith only [K.price, mul_le_mul_of_nonneg_right h K.hZ]
  linarith only [mul_le_mul_of_nonneg_right h₂ K.hg.le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos K.Ap K.hu).le, mul_pos (mul_pos K.Ap K.hu) K.hg]

private theorem gap_main (hg : 0 < K.G) :
    K.G * (K.z * K.D + K.L * K.A * K.u) ≤ K.H * K.A * K.u * (K.A * K.J) := by
  have h₁ := K.gap_GL hg
  have h₂ : K.G * K.z ≤ K.u * K.A * K.J := by
    apply le_of_mul_le_mul_right _ K.hL
    have hz : (K.u - 2) * K.z ≤ K.u * K.L := by
      unfold L
      linarith only [K.ul, show K.L = K.z - 1 by rfl, K.hu]
    linarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg K.Ap.le K.gain),
      mul_le_mul_of_nonneg_right h₁ K.zp.le, mul_pos K.hg K.zp]
  have h₃ := mul_le_mul_of_nonneg_left K.D_upper (mul_pos hg K.zp).le
  have h₄ := mul_le_mul_of_nonneg_right h₂
    (mul_pos K.Ap (show 0 < K.u + 2 by linarith only [K.hu])).le
  have h₅ := mul_le_mul_of_nonneg_right h₁ (mul_pos K.Ap K.hu).le
  have hp := mul_nonneg (mul_pos K.Ap K.hu).le (mul_nonneg K.Ap.le K.gain)
  unfold H
  linarith only [K.gap_g hg, h₃, h₄, h₅, hp,
    mul_nonneg (mul_nonneg K.hu.le K.hY) hp]

/-- The middle gap controls both the constant and linear correction costs. -/
theorem correction : K.d * K.z * K.D ≤ K.A * K.u * (K.A * K.J - K.L * K.d) := by
  rcases le_or_gt K.G 0 with hg | hg
  · rw [K.d_zero hg, zero_mul, zero_mul, mul_zero, sub_zero]
    exact mul_nonneg (mul_pos K.Ap K.hu).le (mul_nonneg K.Ap.le K.gain)
  apply le_of_mul_le_mul_right _ K.hH
  linarith only [K.gap_main hg, congrArg (fun t : ℝ ↦ t * (K.z * K.D + K.L * K.A * K.u))
    (K.dH.trans (max_eq_right hg.le))]

theorem credit : K.L * K.d ≤ K.A * K.J := by
  have hh := K.correction
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (mul_nonneg K.hd K.zp.le) K.hD.le).trans hh) (mul_pos K.Ap K.hu))

theorem credit_scaled : K.δ ≤ K.τ * K.A * K.J := by
  unfold δ
  linarith only [mul_le_mul_of_nonneg_left K.credit K.wt.le]

end
end SPR.N5.FixedFirst.Frame
