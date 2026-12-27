import SPR.N9.TwoPrices.Debit

/-!
# A linear price for the product of three increments
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

/-- Moving all the expense to the first factor can only increase this product
on the indicated range. The bound includes zero increments. -/
theorem absorb {a b c e : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a / 5 + b + c / 2 ≤ e) (he : 10 * e ≤ 3) :
    (1+a)*(1+b)*(1+c) ≤ 1+5*e := by
  have hx : 1+a ≤ 5/2 := by linarith only [h,he,hb,hc]
  have hy : 1+a+5*b ≤ 5/2 := by linarith only [h,he,hc]
  have hz : (1+a)*(1+b) ≤ 1+a+5*b := by
    linarith only [mul_le_mul_of_nonneg_right hx hb,hb]
  apply (mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+c by positivity)).trans
  linarith only [h,mul_le_mul_of_nonneg_right hy hc]

open Relocate
namespace Band
variable (C : Layout)

def small (t : ℝ) := 10*((t-C.v)*budget C) ≤ 3

theorem pack {t : ℝ} (ht : C.v < t) (hs : small C t) :
    (1+(t-C.v)*eA C)*(1+(t-C.v)*eR C)*(1+(t-C.v)*eB C) ≤
      1+5*((t-C.v)*budget C) := by
  have hp := sub_pos.mpr ht
  apply absorb (mul_pos hp (pos_r C)).le
    (mul_pos hp (pos_b C)).le _ hs
  have h := mul_lt_mul_of_pos_left (affording C) hp
  unfold debit at h
  linarith only [h]

theorem growing {x t : ℝ} (hx : x < C.v) (ht : C.v < t) :
    0 < grow C x t :=
  add_pos one_pos (mul_pos (sub_pos.mpr ht) (left_pos hx))

theorem falling {x t : ℝ} (hx : t < x) (ht : C.v < t) :
    0 < fall C x t := by
  apply pos_of_mul_neg_left _ (sub_neg.mpr (ht.trans hx)).le
  rw [fall_eq C (ht.trans hx)]
  exact sub_neg.mpr hx

theorem ratio {x z t : ℝ} (hx : x < z) (hz : z < C.v) (ht : C.v < t) :
    grow C z t ≤ grow C x t * (1+(t-C.v)*(left z C.v-left x C.v)) := by
  have hp := sub_pos.mpr ht
  have hh := mul_pos (mul_pos hp (left_pos (hx.trans hz)))
    (mul_pos hp (sub_pos.mpr (lt_left hx hz)))
  unfold grow
  linarith only [hh]

end Band

end
end SPR.N9.TwoPrices
