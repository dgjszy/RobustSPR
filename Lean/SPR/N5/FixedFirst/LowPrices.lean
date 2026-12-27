import SPR.N5.FixedFirst.Shape

/-!
# Two affine endpoint estimates for the low corner

After clearing positive scales, the first estimate uses L at least C.
For the second, the same ordering pays 2w(1 - w) before the remaining
nonnegative terms are taken into account.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def α := 1 - K.τ * K.a / K.A
def k := K.X * K.D / (K.z * K.A * K.C)
def debt := K.w * K.α - K.τ * K.u + K.w * K.τ * K.β

theorem kp : 0 < K.k :=
  div_pos (mul_pos K.X_pos K.hD) (mul_pos (mul_pos K.zp K.Ap) K.hC)

theorem k_eq : K.k * (K.z * K.A * K.C) = K.X * K.D :=
  div_mul_cancel₀ _ (mul_pos (mul_pos K.zp K.Ap) K.hC).ne'

theorem alpha_eq : K.α * K.A = K.A - K.τ * K.a := by
  unfold α
  linear_combination -(div_mul_cancel₀ (K.τ * K.a) K.Ap.ne')

theorem alpha_le : K.α ≤ 1 :=
  sub_le_self _ (div_pos (mul_pos K.wt K.a_pos) K.Ap).le

theorem debt_le : K.debt ≤ K.w := by
  have h₁ : K.w * K.β ≤ K.u :=
    (mul_le_of_le_one_left K.beta_pos K.hw1).trans K.beta_le
  unfold debt
  linarith only [mul_le_mul_of_nonneg_left K.alpha_le K.hw.le,
    mul_le_mul_of_nonneg_left h₁ K.wt.le]

theorem lower_price : (1 - K.τ) * K.L * (K.C + K.w) ≤ K.k * K.z * K.C := by
  have h : (1 - K.τ) * K.L ≤ K.X := by
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (show K.v ≤ K.L by
      linarith only [K.uv, K.hu]) K.wt.le]
  apply le_of_mul_le_mul_right _ K.Ap
  linarith only [K.k_eq, mul_le_mul_of_nonneg_left K.D_lower K.X_pos.le,
    mul_le_mul_of_nonneg_right h (mul_pos K.Ap (add_pos K.hC K.hw)).le]

private theorem price_at_zero : K.w * K.z * K.C ≤ K.L * (K.C + K.w) := by
  rw [show K.z = K.L + 1 by unfold L; ring]
  linarith only [mul_le_mul_of_nonneg_right K.hw1 (mul_pos K.hL K.hC).le,
    mul_le_mul_of_nonneg_left K.C_lt.le K.hw.le]

private theorem bracket : 2 * K.w * (1 - K.w) * K.C ≤
    K.L * (K.C + K.w + K.C * (K.u - 2 * K.w)) := by
  have h : 2 * K.w * (1 - K.w) ≤ K.C + K.w + K.C * (K.u - 2 * K.w) := by
    rw [K.C_eq]
    linarith only [sq_nonneg K.u, mul_nonneg K.hu.le (sub_nonneg.mpr K.hw1)]
  have h₁ := (mul_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) K.hw).le
    (sub_nonneg.mpr K.hw1)).trans h
  linarith only [mul_le_mul_of_nonneg_left h K.hC.le,
    mul_le_mul_of_nonneg_right K.C_lt.le h₁]

/-- The second endpoint of the low price comparison. -/
theorem price_at_half : 2 * K.w * K.z * K.C ≤
    K.L * (K.C + K.w) + (K.u + K.w * K.a / K.A) * K.z * K.C := by
  have h₁ : 2 * K.C ≤ K.a * K.L / K.A := by
    rw [K.a_eq, le_div_iff₀ K.Ap]
    have hd := K.D_lower
    rw [K.C_eq] at hd ⊢
    linarith only [hd]
  have h₂ : 2 * K.w * K.C * K.C ≤ (K.w * K.a / K.A) * K.z * K.C := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_pos K.hw K.hC).le
    rw [show K.z = K.L + 1 by unfold L; ring]
    have h₄ := mul_pos (div_pos (mul_pos K.hw K.a_pos) K.Ap) K.hC
    simp only [div_eq_mul_inv] at h₃ h₄ ⊢
    linarith only [h₃, h₄]
  have h₃ : 2 * K.w * K.z * K.C ≤ K.L * (K.C + K.w) + K.u * K.z * K.C + 2 * K.w * K.C * K.C := by
    have h := K.bracket
    rw [show K.z = K.L + 1 by unfold L; ring]
    rw [K.C_eq] at h ⊢
    linarith only [h, K.hu, mul_pos K.hu K.hw, sq_nonneg K.u,
      mul_nonneg (sq_nonneg K.u) K.hw.le, mul_nonneg K.hu.le (sq_nonneg K.w)]
  linarith only [h₂, h₃]

private theorem no_correction (hg : K.G ≤ 0) : K.debt ≤ K.k := by
  have h₀ := mul_le_mul_of_nonneg_left K.price_at_zero (sub_nonneg.mpr K.half)
  have h₁ := mul_le_mul_of_nonneg_left K.price_at_half K.wt.le
  apply le_of_mul_le_mul_right _ (mul_pos K.zp K.hC)
  rw [debt, β, K.d_zero hg, zero_mul, zero_div, mul_zero, add_zero, α]
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₀, h₁, K.lower_price]

private theorem corrected (hg : 0 < K.G) : K.debt ≤ K.k := by
  have h₀ : (1 - K.τ) * K.L ≤ K.k * K.z := by
    apply le_of_mul_le_mul_right _ K.hC
    linarith only [K.lower_price, mul_nonneg (sub_nonneg.mpr
      (show K.τ ≤ 1 by linarith only [K.half])) (mul_pos K.hL K.hw).le]
  have h₁ : 1 - 4 * K.τ ≤ K.k := by
    apply le_of_mul_le_mul_right _ K.zp
    unfold L at h₀
    linarith only [h₀, K.scale, K.wt, mul_lt_mul_of_pos_left K.xz K.wt]
  have h₂ : K.w * K.β ≤ K.u - 4 :=
    (mul_le_of_le_one_left K.beta_pos K.hw1).trans (K.beta_active hg)
  unfold debt
  linarith only [h₁, K.hw1, mul_le_mul_of_nonneg_left K.alpha_le K.hw.le,
    mul_le_mul_of_nonneg_left h₂ K.wt.le]

theorem paid : K.debt ≤ K.k := by
  rcases le_or_gt K.G 0 with h | h
  · exact K.no_correction h
  · exact K.corrected h

theorem scalar {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1) :
    0 ≤ (1 - t) * (1 - t - K.debt) + K.w * K.k * t := by
  rcases le_total K.debt (1 - t) with h | h
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h))
      (mul_nonneg (mul_pos K.hw K.kp).le ht)
  have h₀ : K.debt - (1 - t) ≤ K.debt * t := by
    linarith only [mul_nonneg (sub_nonneg.mpr (K.debt_le.trans K.hw1)) (sub_nonneg.mpr hh)]
  have h₁ : (1 - t) * K.debt ≤ K.w * K.k :=
    mul_le_mul (h.trans K.debt_le) K.paid ((sub_nonneg.mpr hh).trans h) K.hw.le
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right h₁ ht]

end
end SPR.N5.FixedFirst.Frame
