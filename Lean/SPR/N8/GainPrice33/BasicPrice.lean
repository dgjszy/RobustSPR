import SPR.N8.GainPrice33.TestPoint

/-!
# Variation of the price and the quarter square
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem pay_pos (b : Bool) {h : ℝ} (hh : 0 < h) : 0 < R.pay b h := by
  cases b
  · exact one_div_pos.mpr (add_pos one_pos (mul_pos H.Dp (add_pos H.zp hh)))
  · exact div_pos H.np H.δp

theorem pay_le (b : Bool) {h k : ℝ} (hp : 0 < h) (h₁ : h ≤ k) :
    R.pay b k ≤ R.pay b h := by
  cases b
  · apply one_div_le_one_div_of_le
      (add_pos one_pos (mul_pos H.Dp (add_pos H.zp hp)))
    gcongr
    exact H.Dp.le
  · exact le_rfl

theorem cut_pos : 0 ≤ R.cut := div_nonneg (sq_nonneg _) (mul_pos H.Cp H.δp).le

theorem cut_lt : R.cut < 1 := by
  rw [cut, div_lt_one (mul_pos H.Cp H.δp)]
  have h : R.C < R.δ := sub_lt_self _ one_pos
  have he : R.C = R.z + R.D := R.gain_C.symm
  apply lt_trans _ (mul_lt_mul_of_pos_left h H.Cp)
  rw [he]
  linarith only [mul_pos H.zp H.Dp]

omit H in
theorem pay_eq : ∃ b, R.b₀ = R.pay b R.H := by
  unfold b₀
  rcases le_total (R.n / R.δ) (1 / (1 + R.D * (R.z + R.H))) with h|h
  · exact ⟨true, min_eq_left h⟩
  · exact ⟨false, min_eq_right h⟩

theorem H_lt : R.H < 1 := sub_lt_self _ H.ip
theorem mH : R.m < R.H := sub_lt_sub_left H.iv _

omit H in
theorem sq_le {k : ℝ} (hl : R.H ≤ k) (hk : k < 1) :
    squareCost k ≤ squareCost R.H := by
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_pos.mpr hk).le (sub_le_sub_left hl _) 2) (by norm_num)

end Valid

end
end SPR.N8.Tail33
