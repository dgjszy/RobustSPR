import SPR.N8.Cap445.Mono

/-!
# Enlarging the product and length on either terminal chart
-/

namespace SPR.N8.Cap445

noncomputable section

def center (z s t d l : ℝ) := pair s t l / (G s d + l) / base s t z

def price (d l : ℝ) := l / (l + (1 + l) * d / 2)

namespace Box

variable {z s t d l : ℝ} (h : Box z s t d l)
include h

theorem center_pos : 0 < center z s t d l :=
  div_pos (div_pos h.pp (add_pos h.gp h.lp)) h.bp

theorem center_mono {u m : ℝ} (ht : t ≤ u) (hl : l ≤ m) (hm : m ≤ 1) :
    center z s t d l ≤ center z s u d m := by
  have hh : Box z s t d m := { h with lp := h.lp.trans_le hl, l1 := hm }
  refine (div_le_div_of_nonneg_right (h.length_mono hl) h.bp.le).trans ?_
  rw [center, div_right_comm _ (G s d + m) (base s t z),
    div_right_comm _ (G s d + m) (base s u z)]
  exact div_le_div_of_nonneg_right (hh.prod_mono ht) (add_pos h.gp hh.lp).le

theorem simple_mono {u m : ℝ} (hd : d = 0) (ht : t ≤ u) (hl : l ≤ m) (hm : m ≤ 1) :
    shifted z s t l ≤ shifted z s u m := by
  subst d
  have hg := h.gp
  have hz := h.zp
  have hs := sub_pos.mpr h.z1
  have he := sub_pos.mpr ((mul_le_of_le_one_left hz hm).trans_lt h.z1)
  have ha : 1 - m * z ≤ 1 - l * z := sub_le_sub_left (mul_le_mul_of_nonneg_right hl hz) _
  have hc := h.center_mono ht hl hm
  have hu := mul_le_mul (div_le_div_of_nonneg_left hs.le he ha) hc h.center_pos.le
    (div_pos hs he).le
  have hh := mul_le_mul_of_nonneg_left hu
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hg.le hz)).le
  unfold shifted
  unfold center at hh
  simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh

theorem original_mono {u m : ℝ} (ht : t ≤ u) (hl : l ≤ m) (hm : m < 1) :
    original z s t d l ≤ original z s u d m := by
  have hg := h.gp
  have hz := h.zp
  have hs := sub_pos.mpr h.z1
  have hd := h.dp
  have hp := h.lp
  have hq := hp.trans_le hl
  have ha : price d l ≤ price d m := by
    rw [price, price, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl hd]
  have hu := mul_le_mul ha (h.center_mono ht hl hm.le) h.center_pos.le
    (show 0 < price d m by unfold price; positivity).le
  have hb := sub_pos.mpr hm
  have hh := (div_le_div_of_nonneg_left (mul_pos
    (show 0 < price d l by unfold price; positivity) h.center_pos).le
    hb (sub_le_sub_left hl 1)).trans (div_le_div_of_nonneg_right hu hb.le)
  have hy := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (1 - z) * (1 + d * z) * (1 + G s d * z) by positivity)
  unfold original
  unfold center price at hy
  simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using hy

end Box

end
end SPR.N8.Cap445
