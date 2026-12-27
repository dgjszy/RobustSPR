import SPR.N9.LastWindow.Relative
import SPR.N9.LastHermite.Physical
import SPR.N9.TerminalGap.Region

/-!
# Uniform cost of moving the first late reading

A single upper bound holds on the entire preceding interval. The
lower bound is the actual weak inequality there. Their combination
eliminates the quadratic and even the value of the ordinary width.
-/
namespace SPR.N9.LastHermite
noncomputable section
open Polynomial SPR.N8
variable {a b k p t : ℝ} {W : ℝ[X]}

theorem weight_falls (hw : Middle.Width W) (ha : 0 < a) (hab : a < b) (hk : 0 < k)
    (ht : b < t) (hp : t < p) :
    weight a b k W p ≤ weight a b k W t := by
  obtain ⟨f, hf, ef⟩ := strip (s := -p - 1) hw ha hab hk
  have hu := ht.trans hp
  have he := restore hf (mul_nonneg hk.le (hw.coeff 4)) (ha.trans hab) ef ht hp
    (by linarith only) (weight_diff (hab.trans ht) ht).hasDerivAt
    (weight_diff (hab.trans hu) hu).hasDerivAt
  linarith only [he.support, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.le) he.slope]

end
end SPR.N9.LastHermite

namespace SPR.N9.FreePin.Layout.Tail
noncomputable section
open Polynomial Shift LastHermite LastWindow SPR.N8 Terminal.Frame
variable {M : Layout} {L : ℝ[X]} (H : M.Tail L) {t : ℝ}
include H

theorem bend_limit :
    2 * L.coeff 2 * (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7) <
      15 * L.eval M.seven.t := by
  refine M.gaps.bend (M.seven.left 7 (by decide) (by decide)) M.order_pq
    (H.at_pin M.seven) (H.at_pin M.sevenH)
    (M.width_positive.slope_nonneg M.seven.pos)
    (M.width_positive.slope_nonneg M.sevenH.pos)
    (raw_cap M.width_positive M.sevenH.pos)
    (M.width_positive.slope_change M.seven.pos M.order_pq)
    H.posP H.positive H.cap ?_ ?_
  · rw [Middle.slope, mul_div_cancel₀ _ H.posP.ne']
    linear_combination exact_quadratic H.bound.degree M.seven.t M.sevenH.t
  · rw [Middle.slope, mul_div_cancel₀ _ H.posQ.ne']
    linear_combination exact_quadratic H.bound.degree M.sevenH.t M.seven.t

theorem uniform_limit (ht : M.D.w 7 < t) (hp : t < M.seven.t) :
    L.eval t < 12 * L.eval M.seven.t := by
  have hh := M.seven.left 7 (by decide) (by decide)
  have ha := M.gaps.lower_scale hh (M.width_positive.slope_nonneg M.seven.pos)
    (H.at_pin M.seven)
  have he := LastWindow.earlier (sub_pos.mpr hh) (sub_lt_sub_right M.order_pq _)
    H.posP H.positive ha H.bend_limit (sub_nonneg.mpr hp.le) (sub_le_sub_left ht.le _)
  rw [Middle.slope, mul_div_cancel₀ _ H.posP.ne'] at he
  linear_combination he + exact_quadratic H.bound.degree M.seven.t t

theorem body_limit (ht : M.D.w 7 < t) (hp : t < M.seven.t) :
    M.lastBody t < 12 * M.lastBody M.seven.t := by
  have hm := (M.six.right 7 (by decide) (by decide)).trans ht
  have hb := M.order_by.trans hm
  have hw : M.lastWeight M.seven.t ≤ M.lastWeight t :=
    weight_falls M.width_positive M.low.pos M.order_ab M.lop hb hp
  have hv : 0 < M.lastWeight M.seven.t := by
    unfold lastWeight weight
    have h₁ := sub_pos.mpr (hb.trans hp)
    have h₂ := sub_pos.mpr (M.order_ab.trans (hb.trans hp))
    exact div_pos (mul_pos M.lop (M.ok.pos _ _ M.seven.pos)) (by positivity)
  have hu : 0 < M.lastBody t := by
    rw [lastBody, cubic_eq hm]
    have h₁ := sub_pos.mpr ((M.six.left 3 (by decide) (by decide)).trans hm)
    have h₂ := sub_pos.mpr ((M.six.left 5 (by decide) (by decide)).trans hm)
    exact div_pos (mul_pos (mul_pos h₁ h₂) (sub_pos.mpr ht)) (pow_pos (sub_pos.mpr hm) _)
  have hn := (M.ok.sheet false true).nonneg _ (M.high.pos.trans hb).le
  rw [H.factor_last hm] at hn
  have hy := sub_nonneg.mp (nonneg_of_mul_nonneg_right hn
    (pow_pos (mul_pos (mul_pos (sub_pos.mpr (M.order_ab.trans hb))
      (sub_pos.mpr hb)) (sub_pos.mpr hm)) _))
  have he := H.uniform_limit ht hp
  rw [(H.last_touch M.seven).1] at he
  apply lt_of_mul_lt_mul_right _ hv.le
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hw hu.le).trans hy).trans_lt he

end
end SPR.N9.FreePin.Layout.Tail
