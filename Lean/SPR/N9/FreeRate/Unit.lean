import SPR.N9.FreeRate.Change

/-!
# Compensation at the unit test
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {H m n k T : ℝ}

set_option maxHeartbeats 1800000 in
private theorem unit_gain (hm : 0 < m) (hn : 1 < n) (hH : m < H) (hT : 0 ≤ T) :
    m * bid 1 n m T 1 < H * bid 1 n H T 1 := by
  have hp := hm.trans hH
  rw [bid_one one_pos hn hm hT,bid_one one_pos hn hp hT,← mul_div_assoc,← mul_div_assoc,
    div_lt_div_iff₀ (total_pos one_pos hn hm hT) (total_pos one_pos hn hp hT)]
  obtain ⟨z,hz,rfl⟩ := exists_pos_add_of_lt' hn
  obtain ⟨x,hx,rfl⟩ := exists_pos_add_of_lt' hH
  rw [← sub_pos]
  unfold value total den
  ring_nf
  positivity

private theorem move_root (hk : 1 < k) (hn : k < n) (hH : 0 < H) (hu : H < 1) (hT : 0 ≤ T) :
    H * bid 1 n H T 1 < (n - 1) * (k - 1) + H * bid k n (k - 1 + H) T 1 := by
  have h₀ := hk.trans hn
  have hp := one_pos.trans hk
  have he := add_pos (sub_pos.mpr hk) hH
  rw [bid_one one_pos h₀ hH hT,bid_one hp hn he hT,← mul_div_assoc,← mul_div_assoc,
    add_div' _ _ _ (total_pos hp hn he hT).ne',
    div_lt_div_iff₀ (total_pos one_pos h₀ hH hT) (total_pos hp hn he hT)]
  convert move_positive (sub_pos.mpr hk) (sub_pos.mpr h₀) hH hu
    (le_add_of_nonneg_right hT) using 1 <;> simp [add_sub_cancel]

/-- Simultaneously move k to one and the gap to m. -/
theorem unit_lower (hk : 1 < k) (hn : k < n) (hm : 0 < m) (hH : m < H) (hu : H < 1)
    (hT : 0 ≤ T) :
    m * bid 1 n m T 1 < (n - 1) * (k - 1) + H * bid k n (k - 1 + H) T 1 :=
  (unit_gain hm (hk.trans hn) hH hT).trans (move_root hk hn (hm.trans hH) hu hT)


end SPR.N9.FreeRate
end
