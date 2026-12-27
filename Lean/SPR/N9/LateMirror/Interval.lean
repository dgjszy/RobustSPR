import SPR.N9.LateMirror.Slope
import SPR.N9.LateMirror.Middle
import SPR.N9.LateMirror.Physical
import SPR.N9.ArcPair.Transfer
import SPR.N9.TrueGain.Residual

/-!
# Reflection bound on the full interval between the last two cubic roots
-/
namespace SPR.N9.FreePin.Layout.Tail
noncomputable section
open Polynomial SPR.N8
variable {M : Layout} {L : ℝ[X]} (H : M.Tail L) {t : ℝ}
include H

theorem last_above (ht : t ≤ M.D.w 7)
    (hr : Middle.slope L M.sevenH.t < 1 / (M.sevenH.t - t)) :
    L.coeff 2 * (M.sevenH.t - t) ^ 2 < L.eval t := by
  have hq := ht.trans_lt (M.sevenH.left 7 (by decide) (by decide))
  rw [Middle.slope, div_lt_div_iff₀ H.posQ (sub_pos.mpr hq)] at hr
  rw [exact_quadratic H.bound.degree M.sevenH.t t]
  linarith only [hr]

/-- The upper residual is strictly above the square with vertex at
the reflection of h across j. No contact after j occurs in this bound. -/
theorem reflected_floor (hd : M.D.w 5 ≤ t) (ht : t ≤ M.D.w 7) :
    L.coeff 2 * (M.D.w 7 - t + M.lengthH) ^ 2 < L.eval t := by
  have hs := (M.ok.mono 4 5 (by decide) (by decide) (by decide)).le.trans hd
  have h := M.terminal_readings
  have hh := h.first_pos
  have hg := M.gap_compare
  have hq := M.sevenH.left 7 (by decide) (by decide)
  have hy : M.lengthH < M.sevenH.t - M.D.w 7 := by
    unfold lengthH
    linarith only [M.reflected_physical, sub_pos.mpr hq]
  rcases le_total M.lengthH (2 * M.lengthM) with ha|ha
  · apply H.cost hs ht
    linarith only [h.products.1, mul_le_mul_of_nonneg_left ha hh.le,
      mul_lt_mul_of_pos_left hg hh]
  by_cases hc : 3 * M.lengthM ≤ M.lengthH ∨ M.D.w 7 - t ≤ M.lengthH / 2
  · have hl : M.lengthH ≤ M.D.w 7 - M.D.w 5 :=
      sub_le_sub_left (M.ok.mono 5 6 (by decide) (by decide) (by decide)).le _
    have hr := M.gaps.slope_test hq (H.at_pin M.sevenH)
      (raw_cap M.width_positive M.sevenH.pos) hd ht ha hl hy.le hc
    have he : M.D.w 7 - t + M.lengthH ≤ M.sevenH.t - t := by linarith only [hy]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) hh).le he 2) H.positive.le)
        (H.last_above ht hr)
  push Not at hc
  have he := h.middle hc.1.le hg.le hc.2.le
  rw [sub_add_sub_cancel', sub_add_sub_cancel'] at he
  have h₀ := H.lower t hs (ht.trans_lt (M.seven.left 7 (by decide) (by decide)))
  rw [← H.top] at h₀
  exact (mul_lt_mul_of_pos_left he H.positive).trans h₀

end
end SPR.N9.FreePin.Layout.Tail
