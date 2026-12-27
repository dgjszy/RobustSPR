import SPR.N9.Variance.Chart
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Strict lower bound for the normal form

The second occurrence of the first weight pays the mixed term.  Only the
case where the centre lies strictly between the middle two nodes needs the
two-square estimate.
-/

namespace SPR.N9.Variance.Chart.Valid

variable {S : Chart}

theorem first_square (h : S.Valid) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.J * (S.m - 1) * t ^ 2 + 2 * S.c * S.J * t * (1 - t) ≤
      S.A * (S.m - 1) * ((t + S.d) ^ 2 / (1 + S.d)) := by
  have ha := h.jp.trans_le h.ap
  have hm := sub_nonneg.mpr h.mp
  have hd := h.dp
  have ht₁ := sub_nonneg.mpr ht'
  have he : (t + S.d) ^ 2 / (1 + S.d) =
      (1 + S.d) * t ^ 2 + 2 * S.d * t * (1 - t) +
      S.d ^ 2 * (1 - t) ^ 2 / (1 + S.d) := by
    field_simp
    ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right h.ap
    (show 0 ≤ (S.m - 1) * t ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.cross
    (show 0 ≤ 2 * t * (1 - t) by positivity)
  have h₃ : 0 ≤ S.A * (S.m - 1) *
      (S.d * t ^ 2 + S.d ^ 2 * (1 - t) ^ 2 / (1 + S.d)) := by positivity
  linarith only [h₁, h₂, h₃]

theorem left_pay (h : S.Valid) :
    S.L * ((1 + S.r ^ 2) / 2 + (1 - S.y) / S.y) <
      S.J * (S.m - 2) + S.B := by
  have hq : S.L * S.q = S.J := mul_div_cancel₀ S.J h.lp.ne'
  have hc := h.cp
  have hd := sub_nonneg.mpr h.cl
  have hl := h.lp
  have ht : 0 ≤ S.L * S.c * (1 - S.c) * S.q ^ 2 := by positivity
  unfold Chart.r
  linarith only [h.left, hq, ht]

theorem interior (h : S.Valid) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    S.L / 2 < S.form t := by
  have hl := h.lp
  have hj := h.jp
  have hk := h.kp
  have hq : S.L * S.q = S.J := mul_div_cancel₀ S.J h.lp.ne'
  have hr : S.L * (S.r - 1) = 2 * (1 - S.c) * S.J := by
    unfold Chart.r
    linear_combination 2 * (1 - S.c) * hq
  have hC : S.L * (S.C / S.L) = S.C := mul_div_cancel₀ S.C hl.ne'
  have hi := mul_le_mul_of_nonneg_left (h.deficit t) hl.le
  have he :
      S.L / 2 + S.L * ((S.r * t - (1 - t)) ^ 2 / 2 +
        (1 - S.y) / S.y * t ^ 2 + (S.C / S.L - 1) * (1 - t) ^ 2) =
      S.L * ((1 + S.r ^ 2) / 2 + (1 - S.y) / S.y) * t ^ 2 -
        2 * (1 - S.c) * S.J * t * (1 - t) + S.C * (1 - t) ^ 2 := by
    linear_combination (1 - t) ^ 2 * hC - t * (1 - t) * hr
  have hjk : 0 ≤ S.J * S.k * t ^ 2 := by positivity
  have hw := mul_lt_mul_of_pos_right h.left_pay (pow_pos ht 2)
  unfold Chart.form
  linarith only [he, hi, hw, hjk, h.first_square ht.le ht']

theorem before (h : S.Valid) {t : ℝ} (ht : t ≤ 0) : S.L / 2 < S.form t := by
  have ha := h.jp.trans_le h.ap
  have hm := sub_nonneg.mpr h.mp
  have hd := h.dp
  have hb := h.bp
  have hk := h.kp
  have hj := h.jp
  have hl := h.lp
  have hc := h.bigC
  have h₁ : 0 ≤ S.J * ((1 + S.k) * t ^ 2 - 2 * t) :=
    mul_nonneg hj.le (sub_nonneg.mpr <| le_trans (by linarith : 2 * t ≤ 0) (by positivity))
  have h₂ : 0 ≤ S.A * (S.m - 1) * ((t + S.d) ^ 2 / (1 + S.d)) := by positivity
  have h₃ : 0 ≤ S.B * t ^ 2 := by positivity
  have h₄ := le_mul_of_one_le_right (show 0 ≤ S.C by linarith only [hc, hl])
    (show 1 ≤ (1 - t) ^ 2 by nlinarith only [ht, sq_nonneg t])
  unfold Chart.form
  linarith only [h₁,h₂,h₃,h₄,hc]

theorem after (h : S.Valid) {t : ℝ} (ht : 1 ≤ t) : S.form 1 ≤ S.form t := by
  have ha := h.jp.trans_le h.ap
  have hm := sub_nonneg.mpr h.mp
  have hd := h.dp
  have hb := h.bp
  have hk := h.kp
  have hj := h.jp
  have hc : 0 < S.C := lt_trans (half_pos h.lp) h.bigC
  have ht₂ : 1 ^ 2 ≤ t ^ 2 := by gcongr
  have h₁ := mul_le_mul_of_nonneg_left ht₂ hb.le
  have h₂ : S.J * ((1 + S.k) * 1 ^ 2 - 2 * 1) ≤
      S.J * ((1 + S.k) * t ^ 2 - 2 * t) := by
    apply mul_le_mul_of_nonneg_left _ hj.le
    linarith only [mul_le_mul_of_nonneg_left ht₂ hk, sq_nonneg (t - 1)]
  have h₃ : S.A * (S.m - 1) * ((1 + S.d) ^ 2 / (1 + S.d)) ≤
      S.A * (S.m - 1) * ((t + S.d) ^ 2 / (1 + S.d)) := by gcongr
  have h₄ : 0 ≤ S.C * (1 - t) ^ 2 := by positivity
  unfold Chart.form
  linarith only [h₁,h₂,h₃,h₄]

/-- The normal form is strictly above half the target for every real centre. -/
theorem bound (h : S.Valid) (t : ℝ) : S.L / 2 < S.form t := by
  rcases le_or_gt t 0 with ht | ht
  · exact h.before ht
  rcases le_or_gt t 1 with ht' | ht'
  · exact h.interior ht ht'
  exact lt_of_lt_of_le (h.interior one_pos le_rfl) (h.after ht'.le)

end SPR.N9.Variance.Chart.Valid

