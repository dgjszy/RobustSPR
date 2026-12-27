import SPR.N8.Head11Gain.Capacity

/-!
# The complementary odd - root ordering forces a long even distance
-/

namespace SPR.N8.Head11Gain

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

variable (hξ : R.c ≤ R.ξ)
include hξ

theorem head_budget : (1 - R.rate) * R.i < R.π - R.c + R.a := by
  have hf : 0 < R.i - R.π + R.ξ - R.η - R.a := by
    linarith only [H.sum, H.ηξ]
  apply lt_of_mul_lt_mul_left _ H.ap.le
  linarith only [H.gain, mul_pos (sub_pos.mpr H.aη) hf,
    mul_le_mul_of_nonneg_left hξ H.ap.le]

theorem paid_I : (1 - R.rate) * R.I < R.rate * R.a := by
  unfold Frame.I
  linarith only [H.head_budget hξ, H.rate_π, H.bc]

theorem lower_π : R.c - R.rate * R.a < R.rate * R.π := by
  linarith only [H.head_budget hξ, mul_lt_mul_of_pos_left H.sum (sub_pos.mpr H.rate_one)]

theorem lower_distance : (1 - R.rate) * R.π < R.rate * (R.n - R.i) := by
  apply lt_of_mul_lt_mul_left _ H.ap.le
  linarith only [mul_lt_mul_of_pos_left H.distance (sub_pos.mpr H.rate_one),
    mul_lt_mul_of_pos_right (H.paid_I hξ) (sub_pos.mpr H.inp)]

theorem small_span (hn : R.n - R.i ≤ R.i - R.c) :
    (1 - 2 * R.rate) * R.π < R.a - (1 - R.rate) * R.c := by
  have h := (H.lower_distance hξ).trans_le (mul_le_mul_of_nonneg_left hn H.rate_pos.le)
  have hh : (2 - 3 * R.rate) * R.π < (1 - R.rate) * (R.i - R.c) := by
    apply lt_of_mul_lt_mul_left _ H.rate_pos.le
    linarith only [mul_lt_mul_of_pos_right h (sub_pos.mpr H.rate_one),
      mul_nonneg (sq_nonneg (1 - 2 * R.rate)) H.πp.le]
  have he := H.paid_I hξ
  unfold Frame.I at he
  linarith only [hh, he]

/-- If ξ is at or above c, the derivative of the early rational factor
already has the required sign throughout the late interval. -/
theorem long_span (h : 1 < R.π) : R.i - R.c < R.n - R.i := by
  by_contra! hn
  have ht := mul_lt_mul_of_pos_left (H.small_span hξ hn) H.rate_pos
  obtain ⟨h₁, h₂⟩ := H.capacity h
  rcases le_total (2 * R.rate) 1 with hl|hl
  · linarith only [ht, h₁, mul_le_mul_of_nonneg_left (H.lower_π hξ).le (sub_nonneg.mpr hl)]
  · linarith only [ht, h₂, mul_le_mul_of_nonneg_left (H.rate_π.trans H.bc).le
      (sub_nonneg.mpr hl)]

end Valid

end
end SPR.N8.Head11Gain
