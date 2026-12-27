import SPR.N5.FixedFirst.Deficit

/-!
# Interpolation weights and identities for the first two contacts

All weights depend only on the normalized box. The gain can be zero and
the virtual lower edge need not have a positive leading coefficient.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def M := 2 + 2 * K.Y + K.Z + K.u * K.d
def τ := 1 / K.M
def h := 1 + K.τ * K.u
def δ := K.τ * K.d * K.L
def X := K.L - K.τ * K.v

theorem hM : 2 ≤ K.M := by
  unfold M
  linarith only [K.hY, K.hZ, mul_nonneg K.hu.le K.hd]

theorem m_bound : K.M ≤ 2 * K.x := by
  have hd := K.d_total
  have hy := K.Y_le
  unfold M
  unfold u at hd hy ⊢
  linarith only [hd, hy]

theorem wt : 0 < K.τ := div_pos zero_lt_one (by linarith only [K.hM])
theorem wt_eq : K.τ * K.M = 1 := div_mul_cancel₀ 1 (by linarith only [K.hM])

theorem half : 2 * K.τ ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_left K.hM K.wt.le, K.wt_eq]

theorem scale : 1 ≤ 2 * K.x * K.τ := by
  linarith only [mul_le_mul_of_nonneg_left K.m_bound K.wt.le, K.wt_eq]

theorem dh : 0 ≤ K.δ := mul_nonneg (mul_nonneg K.wt.le K.hd) K.hL.le

theorem δ_y : K.δ ≤ K.y := by
  have h₁ := mul_le_mul_of_nonneg_left K.d_small K.wt.le
  have h₂ := mul_le_mul_of_nonneg_right (show K.τ ≤ 1 by linarith only [K.half]) K.hY
  rw [one_mul] at h₂
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) K.hL.le).trans_eq K.YL

theorem δ_l : K.δ ≤ K.L * K.τ := by
  unfold δ
  linarith only [mul_le_mul_of_nonneg_left K.d_le (mul_pos K.wt K.hL).le]

theorem middle : 1 < K.h ∧ K.h < K.x := by
  constructor
  · exact lt_add_of_pos_right _ (mul_pos K.wt K.hu)
  have h₁ := mul_le_mul_of_nonneg_right K.half K.hu.le
  unfold h
  unfold u at h₁ ⊢
  linarith only [K.hx, h₁]

theorem X_pos : 0 < K.X := by
  unfold X
  linarith only [K.uv, K.hu, K.hv, mul_le_mul_of_nonneg_right K.half K.hv.le]

/-- Matching the tangents at the first contact. -/
theorem matched : K.τ * (K.m - K.j + K.v) + K.u * K.δ = K.L := by
  have h₁ : K.m - K.j + K.v = K.L * (2 + 2 * K.Y + K.Z) := by
    have h₂ := K.ZL
    have h₃ := K.YL
    unfold y L at h₃
    unfold L at h₂
    unfold v L
    linarith only [h₂, h₃]
  rw [h₁]
  unfold δ
  have h₂ := K.wt_eq
  unfold M at h₂
  linear_combination K.L * h₂

private theorem first_price :
    0 ≤ (1 + (K.x + 1) * K.Y + K.Z) * (1 - K.τ) - K.x * (K.Y - K.τ * K.d) := by
  have h₁ := mul_le_mul_of_nonneg_left K.covers K.wt.le
  have h₂ := K.wt_eq
  unfold M at h₂
  unfold G H at h₁
  rw [show K.x = K.u + 1 by unfold u; ring]
  linarith only [h₁, congrArg (fun t : ℝ ↦ t * (1 + K.Y + K.Z)) h₂]

theorem first : K.x * (K.y - K.δ) ≤ (K.m - K.j * K.x) * (1 - K.τ) := by
  have h₁ : K.m - K.j * K.x = K.L * (1 + (K.x + 1) * K.Y + K.Z) := by
    have h₂ := K.ZL
    have h₃ := K.YL
    unfold y L at h₃
    unfold L at h₂ ⊢
    linarith only [h₂, h₃, congrArg (fun r : ℝ ↦ r * K.x) h₃]
  rw [h₁, ← K.YL]
  unfold δ
  linarith only [mul_nonneg K.hL.le K.first_price]

end
end SPR.N5.FixedFirst.Frame
