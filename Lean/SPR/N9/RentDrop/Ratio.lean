import SPR.N9.Origin115.Bill

/-!
# Discount from an upper bound for the last true even root
-/
namespace SPR.N9.RentDrop
noncomputable section

def ratio (a b t : ℝ) := (t - a) / (t - b)

variable {a b h j δ t u : ℝ}

theorem one (ha : a < b) (ht : b < t) : 1 < ratio a b t :=
  (one_lt_div (sub_pos.mpr ht)).mpr (sub_lt_sub_left ha _)

theorem pos (ha : a < b) (ht : b < t) : 0 < ratio a b t :=
  zero_lt_one.trans (one ha ht)

theorem decrease (ha : a < b) (ht : b < t) (hu : t < u) :
    ratio a b u < ratio a b t := by
  unfold ratio
  rw [div_lt_div_iff₀ (sub_pos.mpr (ht.trans hu)) (sub_pos.mpr ht)]
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hu)]

def half (a b h : ℝ) := 1 - (b - a) / (2 * (h - a))

theorem refund (ha : a < b) (hb : b < h) (hh : h < j) (hj : j < δ)
    (he : δ + a < 2 * j) :
    ratio a b j < half a b h * ratio a b h * ratio a b δ := by
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr (ha.trans hb)
  have h₃ := sub_pos.mpr (hb.trans hh)
  have h₄ := sub_pos.mpr (hb.trans (hh.trans hj))
  have hu : 0 < (j - b) * (δ - a) - 2 * (h - b) * (δ - j) := by
    have hr : 0 < 2 * j - (δ + a) := sub_pos.mpr he
    linarith only [mul_pos h₃ hr,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hj)]
  have hr : half a b h * ratio a b h = 1 + (b - a) / (2 * (h - b)) := by
    unfold half ratio
    field_simp
    ring
  rw [hr]
  unfold ratio
  field_simp
  linarith only [mul_pos (sub_pos.mpr ha) hu]

end
end SPR.N9.RentDrop
