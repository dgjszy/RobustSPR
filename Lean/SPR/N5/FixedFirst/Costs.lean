import SPR.N5.FixedFirst.Deficit

/-!
# Two estimates for the common interpolation correction

The first offsets the possible loss at the highest contact. The second
uses the true odd constant on the small - frequency side.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def β := K.d * K.D / K.A

theorem beta_eq : K.β * K.A = K.d * K.D := div_mul_cancel₀ _ K.Ap.ne'
theorem beta_pos : 0 ≤ K.β := div_nonneg (mul_nonneg K.hd K.hD.le) K.Ap.le

private theorem scale_H (hg : 0 < K.G) : K.Y * K.D ≤ K.A * K.H := by
  have h₁ : K.Y * K.g ≤ K.A * (K.u * K.Z + 1) := by
    apply le_of_mul_le_mul_right _ K.hL
    have h₂ : K.g ≤ K.L := by
      linarith only [K.L_eq, K.hC, mul_nonneg K.he (add_pos K.xp zero_lt_one).le]
    rw [mul_assoc K.Y, mul_comm K.g, ← mul_assoc, K.YL]
    linarith only [mul_le_mul_of_nonneg_right K.y_le K.hg.le,
      mul_le_mul_of_nonneg_left K.price K.Ap.le, mul_le_mul_of_nonneg_right
        (K.active hg).le (mul_nonneg (mul_nonneg K.Ap.le K.hZ) K.hL.le),
      mul_nonneg (mul_nonneg K.Ap.le K.hZ) K.hL.le,
      mul_le_mul_of_nonneg_right K.ha K.hL.le, h₂]
  have h₂ := mul_le_mul_of_nonneg_left K.Y_le K.Ap.le
  unfold H
  linarith only [h₁, h₂, K.Ap, mul_le_mul_of_nonneg_left K.D_upper K.hY]

theorem beta_active (hg : 0 < K.G) : K.β ≤ K.u - 4 := by
  apply le_of_mul_le_mul_right _ K.Ap
  rw [K.beta_eq]
  apply le_of_mul_le_mul_right _ K.hH
  have hp := K.dH.trans (max_eq_right hg.le)
  linarith only [congrArg (fun x ↦ x * K.D) hp, mul_le_mul_of_nonneg_right K.G_le K.hD.le,
    mul_le_mul_of_nonneg_left (K.scale_H hg) (sub_nonneg.mpr (K.active hg).le)]

theorem beta_le : K.β ≤ K.u := by
  rcases le_or_gt K.G 0 with hg | hg
  · simpa only [β, K.d_zero hg, zero_mul, zero_div] using K.hu.le
  · linarith only [K.beta_active hg]

private theorem scale_L (hg : 0 < K.G) : (K.u - 4) * K.D * K.z ≤ K.u * K.L^2 := by
  have h₁ : K.D ≤ K.z := sub_le_self _ K.hp.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (K.active hg).le)
  have h₃ := mul_le_mul_of_nonneg_right h₂ K.zp.le
  rw [show K.z = K.L + 1 by unfold L; ring] at h₃ ⊢
  linarith only [h₃, K.hL, K.ul, mul_le_mul_of_nonneg_right K.ul.le K.hL.le, sq_nonneg K.L]

/-- The shear contribution pays for the correction at every low test. -/
theorem beta_shear (hf : K.q = K.B * K.c * K.z) : K.β * K.z ≤ K.J * K.L := by
  rcases le_or_gt K.G 0 with hg | hg
  · rw [β, K.d_zero hg, zero_mul, zero_div, zero_mul]
    exact mul_nonneg K.gain K.hL.le
  have ha := mul_nonneg K.Ap.le K.gain
  have h₁ := mul_le_mul_of_nonneg_right (K.dH.trans (max_eq_right hg.le)).le
    (mul_pos (mul_pos K.hD K.zp) K.hL).le
  have h₂ := mul_le_mul_of_nonneg_right K.G_le (mul_pos (mul_pos K.hD K.zp) K.hL).le
  have h₃ := mul_le_mul_of_nonneg_left (K.scale_L hg) (mul_nonneg K.hY K.hL.le)
  have h₄ := mul_le_mul_of_nonneg_right (K.height hf hg)
    (mul_nonneg K.hu.le (sq_nonneg K.L))
  have h₅ : 3 * K.u ≤ 2 * K.H := by
    unfold H
    linarith only [K.hu, mul_nonneg K.hu.le (add_nonneg K.hY K.hZ)]
  rw [β, div_mul_eq_mul_div, div_le_iff₀ K.Ap]
  apply le_of_mul_le_mul_right _ (mul_pos K.hH K.hL)
  linarith only [h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_right h₅
    (mul_nonneg ha (sq_nonneg K.L))]

end
end SPR.N5.FixedFirst.Frame
