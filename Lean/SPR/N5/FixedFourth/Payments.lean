import SPR.N5.FixedFourth.CorrectionBounds

/-!
# The interpolation parameter on the entire domain

The first contact uses the positive part of the deficit. Two other
contact estimates use the residual weight after the correction.
-/

namespace SPR.N5.FixedFourth.Band

noncomputable section

variable (K : Band)

/-- Reciprocal interpolation parameter. -/
def M := 2 + 2 * K.Y + K.Z + K.u * K.d
def τ := 1 / K.M
def h := 1 + K.τ * K.u
def δ := K.τ * K.d * K.L
def X := K.L - K.τ * K.v

/-- The uncorrected part of the leading coefficient. -/
def factor := 1 - K.τ * (1 + (K.x - K.p) / K.L)
def R₀ := K.z * K.factor / (K.z - K.p)
def R := K.R₀ + K.τ * K.d

theorem hM : 2 ≤ K.M := by
  unfold M
  linarith only [K.hY, K.hZ, mul_nonneg K.hu.le K.hd]

theorem m_bound : K.M ≤ K.x + 1 + K.Y := by
  have hd := K.d_total
  unfold M
  unfold u at hd ⊢
  linarith only [hd]

theorem wt : 0 < K.τ := div_pos zero_lt_one (by linarith only [K.hM])

theorem wt_eq : K.τ * K.M = 1 := div_mul_cancel₀ 1 (by linarith only [K.hM])

theorem half : 2 * K.τ ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_left K.hM K.wt.le, K.wt_eq]

theorem dh : 0 ≤ K.δ := mul_nonneg (mul_nonneg K.wt.le K.hd) K.hl.le

theorem δ_y : K.δ ≤ K.y := by
  have h₁ := mul_le_mul_of_nonneg_left K.d_small K.wt.le
  have h₂ := mul_le_mul_of_nonneg_right (show K.τ ≤ 1 by linarith only [K.half]) K.hY
  rw [one_mul] at h₂
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) K.hl.le).trans_eq K.YL

theorem δ_l : K.δ ≤ K.L * K.τ := by
  unfold δ
  linarith only [mul_le_mul_of_nonneg_left K.d_le (mul_pos K.wt K.hl).le]

theorem middle : 1 < K.h ∧ K.h < K.x := by
  constructor
  · exact lt_add_of_pos_right _ (mul_pos K.wt K.hu)
  have h₁ := mul_le_mul_of_nonneg_right K.half K.hu.le
  unfold h
  unfold u at h₁ ⊢
  linarith only [K.hx, h₁]

theorem X_pos : 0 < K.X := by
  unfold X
  linarith only [K.uz, K.hu, K.hv, mul_le_mul_of_nonneg_right K.half K.hv.le]

theorem factor_eq : K.factor * K.L = K.L - K.τ * (K.L + K.x - K.p) := by
  unfold factor
  linear_combination -K.τ * (div_mul_cancel₀ (K.x - K.p) K.hl.ne')

theorem factor_pos : 0 < K.factor := by
  apply pos_of_mul_pos_left _ K.hl.le
  rw [K.factor_eq]
  have h₁ : 0 < K.L + K.x - K.p := by linarith only [K.hl, K.px]
  have h₂ := mul_le_mul_of_nonneg_right K.half h₁.le
  unfold L at h₂ ⊢
  linarith only [h₂, K.room]

theorem factor_le : K.factor ≤ 1 :=
  sub_le_self _ (mul_nonneg K.wt.le
    (add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr K.px.le) K.hl.le)))

theorem R₀_pos : 0 < K.R₀ :=
  div_pos (mul_pos K.z_pos K.factor_pos) (sub_pos.mpr K.pz)

theorem R_pos : 0 < K.R :=
  add_pos_of_pos_of_nonneg K.R₀_pos (mul_nonneg K.wt.le K.hd)

theorem R₀_eq : K.R₀ * (K.z - K.p) = K.z * K.factor :=
  div_mul_cancel₀ _ (sub_pos.mpr K.pz).ne'

theorem R_eq : K.R * K.L * (K.z - K.p) =
    K.z * (K.z - K.h - K.τ * (K.z - K.p)) + K.δ * (K.z - K.p) := by
  unfold R h δ
  have h₁ := K.R₀_eq
  have h₂ := K.factor_eq
  unfold u L at ⊢
  unfold L at h₂
  linear_combination (K.z - 1) * h₁ + K.z * h₂

/-- Interpolation at the first squared frequency. -/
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
  linarith only [h₁, congrArg (fun y : ℝ ↦ y * (1 + K.Y + K.Z)) h₂]

/-- The corrected first contact inequality, without a case on j. -/
theorem first : K.x * (K.y - K.δ) ≤ (K.m - K.j * K.x) * (1 - K.τ) := by
  have h₁ : K.m - K.j * K.x = K.L * (1 + (K.x + 1) * K.Y + K.Z) := by
    have h₂ := K.YL
    have h₃ := K.ZL
    unfold y L at h₂
    unfold L at h₃ ⊢
    linarith only [h₂, h₃, congrArg (fun r : ℝ ↦ r * K.x) h₂]
  rw [h₁, ← K.YL]
  unfold δ
  linarith only [mul_nonneg K.hl.le K.first_price]

end
end SPR.N5.FixedFourth.Band
