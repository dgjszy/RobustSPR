import SPR.N9.TrueGain.Combined
import SPR.N9.TerminalGap.Region

/-!
# Propagating the gain to the upper quadratic without moving the origin
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section
variable (R : Roots) {p A U : ℝ}

theorem last_slope (ht : R.j < p) (hu : U ≤ 4 / p) (h : R.Station p A U) :
    A < 1 / (p - R.j) := by
  have hm := R.mj.trans ht
  have hd := left R.dm hm
  have hc := left ((R.cs.trans R.sd).trans R.dm) hm
  have b := R.bc.trans ((R.cs.trans R.sd).trans (R.dm.trans hm))
  have ha := left R.pa (R.ab.trans b)
  have hb := left (R.pa.trans R.ab) b
  unfold Station at h
  unfold invAt at h hd hc ha hb
  simp only [sub_zero,div_eq_mul_inv] at h hd hc ha hb hu ⊢
  linarith only [h,hu,hd,hc,ha,hb]

end
end SPR.N9.TerminalGap.Roots

namespace SPR.N9.FreePin.Layout.Tail
open Polynomial SPR.N8
noncomputable section
variable {M : Layout} {L : ℝ[X]} (H : M.Tail L) {R : ℝ}

theorem rate_shift (hl : L.natDegree ≤ 2) (x y : ℝ) :
    L.derivative.eval y = L.derivative.eval x + 2*L.coeff 2*(y-x) := by
  have h := L.natDegree_derivative_le
  simp only [eval_eq_sum_range' (show L.derivative.natDegree < 2 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  ring

include H

theorem last_value : L.coeff 2 * (M.sevenH.t - M.D.w 7) ^ 2 < L.eval (M.D.w 7) := by
  have hj := M.sevenH.left 7 (by decide) (by decide)
  have h := M.gaps.last_slope hj
    (raw_cap M.width_positive M.sevenH.pos) (H.at_pin M.sevenH)
  change Middle.slope L M.sevenH.t < 1 / (M.sevenH.t - M.D.w 7) at h
  rw [Middle.slope,div_lt_div_iff₀ H.posQ (sub_pos.mpr hj)] at h
  rw [exact_quadratic H.bound.degree M.sevenH.t (M.D.w 7)]
  linarith only [h]

theorem final_cost (hr : 0 < R)
    (h : R ^ 2 < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7)) :
    L.coeff 2 * (max R (R ^ 2 * M.mandatory)) ^ 2 < L.eval (M.D.w 7) := by
  have hj := M.sevenH.left 7 (by decide) (by decide)
  have h₁ := mul_lt_mul_of_pos_right (sub_lt_sub_right M.order_pq (M.D.w 7))
    (sub_pos.mpr hj)
  rw [← pow_two] at h₁
  have h₂ := lt_of_pow_lt_pow_left₀ 2 (sub_pos.mpr hj).le (h.trans h₁)
  have hu := max_lt h₂ (M.last_required h)
  have he := pow_lt_pow_left₀ hu (hr.le.trans (le_max_left _ _)) (by decide : 2 ≠ 0)
  exact (mul_lt_mul_of_pos_left he H.positive).trans H.last_value

theorem falling_cost
    (h : R ^ 2 < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7))
    (hw : 5 * (M.D.w 7 - M.high.t) ≤ 8 * (M.D.w 7 - M.D.w 5))
    (hl : 9 * (M.D.w 7 - M.six.t) ≤ M.D.w 7 - M.D.w 5)
    (hu : 4 * (M.D.w 7 - M.D.w 5) ≤ M.D.w 7) :
    L.derivative.eval (M.D.w 7) + 2 * L.coeff 2 * max R (R ^ 2 * M.mandatory) < 0 := by
  have hd := H.decline hw hl hu
  rw [rate_shift H.bound.degree (M.D.w 7) M.sevenH.t] at hd
  have h₁ := mul_lt_mul_of_pos_right (sub_lt_sub_right M.order_pq (M.D.w 7))
    (sub_pos.mpr (M.sevenH.left 7 (by decide) (by decide)))
  rw [← pow_two] at h₁
  have h₂ := lt_of_pow_lt_pow_left₀ 2 (sub_pos.mpr
    (M.sevenH.left 7 (by decide) (by decide))).le (h.trans h₁)
  have he := max_lt h₂ (M.last_required h)
  linarith only [hd,mul_lt_mul_of_pos_left he H.positive]

end
end SPR.N9.FreePin.Layout.Tail
