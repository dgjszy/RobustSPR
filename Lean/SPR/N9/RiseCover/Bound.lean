import SPR.N9.RiseCover.State

/-!
# Two displaced factors with a capped slope

The coefficient multiplying the product varies with the low pole bound.
Its truncation at one permits both factors to increase, and its Lipschitz
constant permits the simultaneous increase of the low pole bound.
-/

noncomputable section
namespace SPR.N9.RiseCover

def pair (m a b : ℝ) := a + b - m * a * b

def cap (d α x : ℝ) := min 1 (d + x * α)

variable {a b x y m n d α : ℝ}

theorem pair_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y)
    (hu : x ≤ 1) (hv : y ≤ 1) (hm : m ≤ n) (hi : m ≤ 1) :
    pair n a b ≤ pair m x y := by
  have h₁ : m * b ≤ 1 := (mul_le_of_le_one_left hb hi).trans (hy.trans hv)
  have h₂ : m * x ≤ 1 := (mul_le_of_le_one_left (ha.trans hx) hi).trans hu
  unfold pair
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg ha hb),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hy)]

theorem pair_pos (ha : 0 < a) (hb : 0 ≤ b) (hu : a ≤ 1) (hi : m ≤ 1) :
    0 < pair m a b := by
  have h₁ : m * a ≤ 1 := (mul_le_of_le_one_left ha.le hi).trans hu
  unfold pair
  linarith only [ha,mul_nonneg (sub_nonneg.mpr h₁) hb]

theorem cap_diff (h : x ≤ y) (hi : α ≤ 1) :
    cap d α y - cap d α x ≤ y - x := by
  unfold cap
  rcases min_choice 1 (d + x * α) with h'|h' <;> rw [h']
  · linarith only [h,min_le_left (1:ℝ) (d + y * α)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi),
    min_le_right (1:ℝ) (d + y * α)]

theorem pair_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ 1) (hv : b ≤ 1)
    (hp : 0 ≤ x) (hi : x ≤ 1) (h : x ≤ y) (ht : α ≤ 1) :
    x * pair (cap d α x) a b ≤ y * pair (cap d α y) a b := by
  have hc : y * cap d α y - x * cap d α x ≤ 2 * (y - x) := by
    have h₁ : cap d α y ≤ 1 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left (cap_diff (d := d) h ht) hp,
      mul_le_of_le_one_left (sub_nonneg.mpr h) hi,
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)]
  have hd : 2 * (a * b) ≤ a + b := by
    linarith only [mul_le_of_le_one_right ha hv, mul_le_of_le_one_left hb hu]
  unfold pair
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h)]

end SPR.N9.RiseCover
end
