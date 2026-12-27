import SPR.N9.FreeLoss.Front
import SPR.N9.FreeOptics.Seventh

/-!
# The ordered poles cap the full loss by one, including the seventh row
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

private theorem ordered_ratio {a b t q : ℝ} (ha : a < b) (hb : b < t) (hq : t < q) :
    (q - a) / (q - b) < (t - a) / (t - b) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hb.trans hq)) (sub_pos.mpr hb)]
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hq)]

def headTail (t : ℝ) := (t - C.α) / (t - C.ξ) / t

theorem head_split (t : ℝ) :
    C.leadingPart t / (t - C.v) =
      (t - C.r) / (t - C.c) * ((t - C.s) / (t - C.v)) * C.headTail t := by
  unfold leadingPart upperShape firstRatio headTail
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem head_step {t : ℝ} (ht : C.v < t) (hq : t < C.q) :
    C.leadingPart C.q / (C.q - C.v) < C.leadingPart t / (t - C.v) := by
  have h₁ := ordered_ratio (C.ra.trans C.ac) (C.cv.trans ht) hq
  have h₂ := ordered_ratio C.sv ht hq
  have h₃ : C.headTail C.q < C.headTail t := div_lt_div₀
    (ordered_ratio (C.αz.trans C.zξ) (C.ξv.trans ht) hq) hq.le
    (div_pos (sub_pos.mpr (C.α_v.trans ht)) (sub_pos.mpr (C.ξv.trans ht))).le
    (C.vpos.trans ht)
  have hr := div_pos (sub_pos.mpr (C.rv.trans ht)) (sub_pos.mpr (C.cv.trans ht))
  have hs := div_pos (sub_pos.mpr (C.sv.trans C.vq)) (sub_pos.mpr C.vq)
  have hp : 0 < C.headTail C.q := div_pos
    (div_pos (sub_pos.mpr (C.α_v.trans C.vq)) (sub_pos.mpr (C.ξv.trans C.vq)))
    (C.vpos.trans C.vq)
  rw [C.head_split,C.head_split]
  exact mul_lt_mul (mul_lt_mul h₁ h₂.le hs hr.le) h₃.le hp
    (mul_pos hr (hs.trans h₂)).le

def capped (t : ℝ) := min 1 (C.combinedLoss t)

theorem capped_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.capped t :=
  lt_min one_pos (add_pos (C.shapeLoss_pos ht) (C.firstLoss_pos ht))

theorem capped_le (t : ℝ) : C.capped t ≤ 1 := min_le_left _ _

theorem head_cap {t : ℝ} (ht : C.v < t) (hq : t < C.q) :
    (1 - C.capped t * C.relDist t) * C.leadingPart C.q < C.leadingPart t := by
  unfold capped
  rcases le_total 1 (C.combinedLoss t) with h | h
  · rw [min_eq_left h,one_mul]
    have he : 1 - C.relDist t = (t - C.v) / (C.q - C.v) := by
      have := sub_pos.mpr C.vq
      unfold relDist
      field_simp
      ring
    rw [he,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr C.vq),mul_comm]
    exact (div_lt_div_iff₀ (sub_pos.mpr C.vq) (sub_pos.mpr ht)).mp (C.head_step ht hq)
  · rw [min_eq_right h]
    exact C.combine_head ht.le hq


end SPR.N9.FreePin.Layout
end
