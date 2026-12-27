import SPR.N9.LastOdd.Factors
import SPR.N9.CrossedMean.Shift
import SPR.N9.ProjectedGap.Direct

/-!
# Reading the odd width at the fifth pin and the upper endpoint at root six
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift Terminal Frame FourValues
variable (M : Layout)

def oddReading :=
  let h := M.D.w 6
  (M.D.Q true true).eval h / ((h - M.D.w 3) * (h - M.D.w 5) * (M.D.w 7 - h))

theorem odd_reading :
    M.oddReading = M.lo * (-(M.D.A false true).eval (M.D.w 6)) := by
  have ha := sub_pos.mpr (M.ok.mono 3 6 (by decide) (by decide) (by decide))
  have hb := sub_pos.mpr (M.ok.mono 5 6 (by decide) (by decide) (by decide))
  have hc := sub_pos.mpr (M.ok.mono 6 7 (by decide) (by decide) (by decide))
  dsimp only [oddReading]
  rw [Data.Q, eval_add, eval_mul, eval_mul, M.ok.weak true 6 (by decide) (by decide) (by decide)]
  rw [M.ok.lo_factor]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  unfold lo
  rw [div_eq_iff (mul_pos (mul_pos ha hb) hc).ne']
  ring

theorem negative_lower {t : ℝ} (hv : M.fourH.t ≤ t) (hp : t ≤ M.seven.t) :
    (M.D.A false true).eval t < (M.D.W false).eval t := by
  have hK := (M.fourH.after false false 2 (by decide) (by decide)).trans_le hv
  have hN := hp.trans_lt (M.seven.before false false 3 (by decide) (by decide))
  have h₀ := (M.ok.bands false false false false 0 2 (by decide)).trans hK
  have h₁ := (M.ok.bands false false false false 1 2 (by decide)).trans hK
  rw [Data.W, eval_sub, M.ok.edge_eval false false t]
  rw [sub_eq_add_neg]
  apply lt_add_of_pos_right
  apply neg_pos.mpr
  exact (mul_neg_of_pos_of_neg (M.ok.top _ _)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁))
      (sub_pos.mpr hK)) (sub_neg.mpr hN)))

theorem paid_identity : M.paid = M.lo * (M.D.W false).eval M.fourH.t := by
  simpa only [one_mul, zero_mul, add_zero, CrossedMean.action] using M.paid_pair 1 0

theorem last_data :
    M.D.z false true 0 < M.first.t ∧ M.first.t < M.fourH.t ∧
    M.low.t < M.D.z false true 1 ∧ M.D.z false true 1 < M.fourH.t ∧
    M.fourH.t < M.five.t ∧ M.five.t < M.D.z false true 2 ∧
    M.D.z false true 2 < M.D.w 6 ∧ M.D.w 6 < M.D.z false true 3 ∧
    M.D.z false true 3 < M.six.t ∧ M.six.t < M.D.w 7 ∧ M.D.w 7 < M.seven.t := by
  have restore {x y : ℝ} (h : x - M.zero < y - M.zero) : x < y := by linarith only [h]
  have hv := M.su.trans (M.ui.trans (M.iK.trans M.Kv))
  have hs := M.zr.trans (M.early_order.1.trans M.strictCS)
  exact ⟨restore (M.ωα.trans M.αz), restore (hs.trans hv),
    restore M.aη, restore (M.ηξ.trans (M.left_s.2.trans hv)),
    restore (M.vd.trans M.dx), restore M.xk,
    restore M.kh, restore M.hn, restore M.ny,
    restore M.yj, restore M.jp⟩

end
end SPR.N9.FreePin.Layout
