import SPR.N9.TrueGain.Product

/-!
# One measured value of a quartic gives opposing width bounds

The first two roots lie below the measurement, the third lies between
the fifth and sixth weak roots, and the fourth precedes the seventh pin.
-/
namespace SPR.N9.LastOdd
noncomputable section
open TrueGain

def late (a x h m t : ℝ) :=
  t / h * ((t - a) / (h - a)) * ((t - x) / (h - x)) * ((t - m) / (m - h))

def early (z b x h m v : ℝ) :=
  (v - z) / (h - z) * ((v - b) / (h - b)) * ((x - v) / (h - x)) * ((m - v) / (m - h))

variable {ω η k n h m a x t g v b z : ℝ}

theorem after_h (hg : 0 < g) (ho : 0 < ω) (hw : ω < h)
    (ha : a < η) (he : η < h) (hx : x < k) (hk : k < h)
    (hn : h < n) (hm : n < m) (ht : m < t) :
    late a x h m t * (-TrueGain.eval g ω η k n h) < TrueGain.eval g ω η k n t := by
  have hh := hn.trans (hm.trans ht)
  have ha₀ := sub_pos.mpr (ha.trans he)
  have hx₀ := sub_pos.mpr (hx.trans hk)
  have hh₀ := ho.trans hw
  have ht₀ := hh₀.trans hh
  have hm₀ := sub_pos.mpr (hn.trans hm)
  have h₁ := sub_pos.mpr hw
  have h₂ := sub_pos.mpr he
  have h₃ := sub_pos.mpr hk
  have h₄ := sub_pos.mpr hn
  have hp : 0 < -TrueGain.eval g ω η k n h := by
    unfold TrueGain.eval
    rw [← neg_sub n h]
    simp only [mul_neg, neg_neg]
    positivity
  have l₁ := TrueGain.left ho hw hh
  rw [sub_zero, sub_zero] at l₁
  have l₂ := TrueGain.left ha he hh
  have l₃ := TrueGain.left hx hk hh
  have l₄ := TrueGain.middle hn hm ht
  have hm₁ := sub_pos.mpr ht
  have lo := sub_pos.mpr (hw.trans hh)
  have le := sub_pos.mpr (he.trans hh)
  have lk := sub_pos.mpr (hk.trans hh)
  have ln := sub_pos.mpr (hm.trans ht)
  have h₅ := sub_pos.mpr ((ha.trans he).trans hh)
  have h₆ := sub_pos.mpr ((hx.trans hk).trans hh)
  have hc : late a x h m t <
      (t - ω) / (h - ω) * ((t - η) / (h - η)) * ((t - k) / (h - k)) * ((t - n) / (n - h)) := by
    unfold late
    gcongr
  refine (mul_lt_mul_of_pos_right hc hp).trans_eq ?_
  unfold TrueGain.eval
  field_simp
  ring

theorem before_h (hg : 0 < g) (ho : ω < z) (hz : z < v)
    (he : η ≤ b) (hb : b < v) (hv : v < x) (hx : x < k)
    (hk : k < h) (hn : h < n) (hm : n < m) :
    early z b x h m v * (-TrueGain.eval g ω η k n h) < TrueGain.eval g ω η k n v := by
  have hh := hv.trans (hx.trans hk)
  have h₀ := sub_pos.mpr (ho.trans (hz.trans hh))
  have h₁ := sub_pos.mpr (he.trans_lt (hb.trans hh))
  have h₂ := sub_pos.mpr hk
  have h₃ := sub_pos.mpr hn
  have h₄ := sub_pos.mpr (hz.trans hh)
  have h₅ := sub_pos.mpr (hb.trans hh)
  have h₆ := sub_pos.mpr (hx.trans hk)
  have h₇ := sub_pos.mpr (hn.trans hm)
  have hp : 0 < -TrueGain.eval g ω η k n h := by
    unfold TrueGain.eval
    rw [← neg_sub n h]
    simp only [mul_neg, neg_neg]
    positivity
  have l₁ : (v - z) / (h - z) < (v - ω) / (h - ω) := by
    rw [div_lt_div_iff₀ h₄ h₀]
    linarith only [mul_pos (sub_pos.mpr ho) (sub_pos.mpr hh)]
  have l₂ : (v - b) / (h - b) ≤ (v - η) / (h - η) := by
    rw [div_le_div_iff₀ h₅ h₁]
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_pos.mpr hh).le]
  have l₃ : (x - v) / (h - x) < (k - v) / (h - k) := by
    rw [div_lt_div_iff₀ h₆ h₂]
    linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hh)]
  have l₄ : (m - v) / (m - h) < (n - v) / (n - h) := by
    rw [div_lt_div_iff₀ h₇ h₃]
    linarith only [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hh)]
  have hl := mul_lt_mul l₁ l₂ (div_pos (sub_pos.mpr hb) h₅)
    (div_pos (sub_pos.mpr (ho.trans hz)) h₀).le
  have hr := div_pos (sub_pos.mpr (hv.trans hx)) h₂
  have hl₀ := mul_pos (div_pos (sub_pos.mpr (ho.trans hz)) h₀)
    (div_pos (sub_pos.mpr (he.trans_lt hb)) h₁)
  have hu := mul_lt_mul hl l₃.le (div_pos (sub_pos.mpr hv) h₆) hl₀.le
  have hc := mul_lt_mul hu l₄.le (div_pos (sub_pos.mpr (hh.trans (hn.trans hm))) h₇)
    (mul_pos hl₀ hr).le
  refine (mul_lt_mul_of_pos_right hc hp).trans_eq ?_
  unfold TrueGain.eval
  field_simp
  ring

end
end SPR.N9.LastOdd
