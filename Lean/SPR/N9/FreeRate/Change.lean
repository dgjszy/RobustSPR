import SPR.N9.FreeRate.Transfer

/-!
# Clearing the bid denominators before moving the third root
-/

noncomputable section
namespace SPR.N9.FreeRate

/-- Cleared numerator at the unit test. Y = T + 1. -/
def value (k n K Y : ℝ) :=
  Y * (n * den k n K (Y - 1) + K * k * (k + Y - 1))

/-- Cleared denominator at the unit test. -/
def total (k n K Y : ℝ) :=
  Y * den k n K (Y - 1) + K * (n - k + K) * ((k + n + Y - 1) * Y + k * n)

variable {k n K T : ℝ}

theorem total_pos (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T) :
    0 < total k n K (1 + T) := by
  have hp := hk.trans hn
  have hd := den_pos hk hp hK hT
  have ha := sub_pos.mpr hn
  rw [total,add_sub_cancel_left,add_sub_assoc,add_sub_cancel_left]
  positivity

theorem bid_one (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T) :
    bid k n K T 1 = value k n K (1 + T) / total k n K (1 + T) := by
  have hp := hk.trans hn
  have hd := den_pos hk hp hK hT
  have he := total_pos hk hn hK hT
  have h₀ := debit_pos hk hn hK hT one_pos
  rw [bid,div_eq_div_iff (add_pos one_pos h₀).ne' he.ne']
  unfold debit total value space
  rw [add_sub_cancel_left]
  field_simp
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- Extract the only potentially negative monomial before expanding. -/
theorem move_positive {x z H Y : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hH : 0 < H) (h₁ : H < 1) (hY : 1 ≤ Y) :
    H * value 1 (1 + z) H Y * total (1 + x) (1 + z) (x + H) Y <
      (z * x * total (1 + x) (1 + z) (x + H) Y + H * value (1 + x) (1 + z) (x + H) Y) * total 1 (1 + z) H Y := by
  have hy := one_pos.trans_le hY
  have hh : 0 < Y^2 - H := by nlinarith
  rw [← sub_pos]
  apply lt_of_lt_of_le (show 0 < x * (H + z) * (Y + z) * (z + 1) * Y * (Y^2 - H) by positivity)
  rw [← sub_nonneg]
  unfold value total den
  ring_nf
  positivity

end SPR.N9.FreeRate
end
