import SPR.N8.Radius.Forms

/-!
# Reading the two-variable sign tests on a ray and a half-open segment
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open Lean.Grind.CommRing Slope.Test Slope.Mixed

theorem split {l r t : ℝ} (hl : l ≤ t) (hr : t < r) :
    ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ t = l + (r - l) * y := by
  have hp := sub_pos.mpr (hl.trans_lt hr)
  refine ⟨(t-l)/(r-l),div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_lt_one hp).mpr (by linarith),?_⟩
  rw [mul_div_cancel₀ _ hp.ne']
  ring

theorem pay {a e L : ℝ} (hp : 4 ≤ a) (he : 0 ≤ e)
    (h₁ : 0 < b₁ a e) (hl : 12 < L)
    (hb : b₁ a e * L < upper a e ∨ N 12 * b₁ a e * L < atThree a e)
    (m d : ℕ) (h : 0 ≤ c₀ m d a e) (ht : 0 ≤ leftTest m d a e)
    (hu : 0 ≤ rightTest m d a e ∨ a₀ a e ≤ 0) :
    0 ≤ c₀ m d a e + L * c₁ m d a e := by
  rcases le_or_gt 0 (c₁ m d a e) with hc|hc
  · exact add_nonneg h (mul_nonneg (by linarith only [hl]) hc)
  have hh : b₁ a e * L < upper a e ∨
      (N 12 * b₁ a e * L < atThree a e ∧ 0 ≤ rightTest m d a e) := by
    rcases hb with hb|hb
    · exact .inl hb
    rcases hu with hu|hu
    · exact .inr ⟨hb,hu⟩
    left
    unfold atThree at hb
    norm_num [N] at hb
    linarith only [hb,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ a+e-4 by linarith only [hp,he]) hu]
  apply le_of_mul_le_mul_left _ h₁
  unfold leftTest at ht
  rcases hh with h|⟨h,k⟩
  · linarith only [ht,mul_lt_mul_of_neg_right h hc]
  · unfold rightTest at k
    norm_num [N] at h k
    linarith only [k,mul_lt_mul_of_neg_right h hc]

end
end SPR.N8.Radius
