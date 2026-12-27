import SPR.N9.Pole.Exterior

/-!
# The price on the second chord from a positive expansion
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {p : ℝ[X]} {a b u c d y e n r x t : ℝ}

def price (p : ℝ[X]) (a y e n r t : ℝ) :=
  slope p y a + p.coeff 5*(t-a) + e*((t-a)/t) + n*((t-a)/(y-t)^2) + r*((t-a)/(y-t))

theorem price_mono (ha : 0 < a) (hx : a < x) (ht : x < t) (hy : t < y)
    (hq : 0 ≤ p.coeff 5) (he : 0 ≤ e) (hn : 0 ≤ n) (hr : 0 ≤ r) :
    price p a y e n r x ≤ price p a y e n r t := by
  have h₁ := ha.trans hx
  have h₃ := sub_pos.mpr hy
  have h₄ := h₁.trans ht
  have h₅ : (x-a)/x ≤ (t-a)/t := by
    rw [div_le_div_iff₀ h₁ h₄]
    linarith only [mul_pos ha (sub_pos.mpr ht)]
  unfold price
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    (div_le_div₀ (sub_pos.mpr (hx.trans ht)).le (sub_le_sub_right ht.le a)
      h₃ (sub_le_sub_left ht.le y)) hr)
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    (div_le_div₀ (sub_pos.mpr (hx.trans ht)).le (sub_le_sub_right ht.le a)
      (sq_pos_of_pos h₃) (pow_le_pow_left₀ h₃.le (sub_le_sub_left ht.le y) 2)) hn)
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.le a) hq) _)
    (mul_le_mul_of_nonneg_left h₅ he)

namespace Expansion

variable (h : Expansion p a y e n r)
include h

theorem read_price (ht : 0 < t) (hy : t < y) :
    value p y t = value p y a + (t-a)*price p a y e n r t := by
  rw [h.inside ht hy]
  unfold price
  ring

/-- No integration, and only the early chord is needed to lower bound the slope. -/
theorem growth (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) (hy : d < y)
    (hu : c < u) (hq : 0 ≤ p.coeff 5) (h₀ : 0 < p.eval 0) (hn : 0 ≤ p.eval y)
    (hr : 0 < r)
    (hh : value p y a * (u - a) < value p y b * (u - b)) :
    ((c-a)+(u-b)) * value p y d > ((d-a)+(u-b)) * value p y c := by
  have h₁ := h.ep h₀
  have h₂ := h.nn hn ha (hb.trans (hc.trans (hd.trans hy)))
  have he := price_mono ha hb hc (hd.trans hy) hq h₁.le h₂ hr.le
  have hf := price_mono ha (hb.trans hc) hd hy hq h₁.le h₂ hr.le
  rw [h.read_price (ha.trans hb) (hc.trans (hd.trans hy))] at hh
  have hp : value p y a < (u-b)*price p a y e n r c := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp
    linarith only [hh,mul_le_mul_of_nonneg_left he (mul_pos (sub_pos.mpr hb)
      (sub_pos.mpr (hc.trans hu))).le]
  rw [h.read_price (ha.trans (hb.trans (hc.trans hd))) hy,
    h.read_price (ha.trans (hb.trans hc)) (hd.trans hy)]
  have ht := mul_pos (add_pos (sub_pos.mpr (hb.trans hc)) (sub_pos.mpr (hc.trans hu)))
    (sub_pos.mpr (hb.trans (hc.trans hd)))
  linarith only [mul_le_mul_of_nonneg_left hf ht.le,mul_lt_mul_of_pos_left hp (sub_pos.mpr hd)]

end Expansion

end
end SPR.N9.Pole

