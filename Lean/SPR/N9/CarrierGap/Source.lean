import SPR.N9.SixthLine.Cap

/-!
# Paying for the entire lower corner at h using the width at x

The value at h contains two contributions. Charge the first to the
ordinary growth from x to h and the second to a trial point after j.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Shift Polynomial Terminal.Frame
variable (M : Layout)

def oddAt (t : ℝ) := M.lo * (M.D.W false).eval t
def lossAt (t : ℝ) := (t - M.D.w 3) * (t - M.D.w 5) * (M.D.w 7 - t)

def paymentAt (p : ℝ) :=
  (M.D.w 6) ^ 4 / M.five.t ^ 4 + p ^ 4 / M.sixthPrice p

theorem oddAt_pos {t : ℝ} (ht : 0 < t) : 0 < M.oddAt t :=
  mul_pos M.lop (M.ok.pos _ _ ht)

theorem lossAt_pos : 0 < M.lossAt M.five.t :=
  mul_pos (mul_pos (sub_pos.mpr (M.five.left 3 (by decide) (by decide)))
    (sub_pos.mpr (M.five.left 5 (by decide) (by decide))))
    (sub_pos.mpr (M.five.right 7 (by decide) (by decide)))

theorem lower_reading (t : ℝ) :
    (M.D.Q false false).eval t = (M.D.Q true false).eval t + M.lossAt t * M.oddAt t := by
  unfold Data.Q oddAt lossAt Data.W
  rw [M.ok.lo_factor]
  simp only [lo, eval_add, eval_sub, eval_mul, eval_X, eval_C]
  ring

theorem lower_x :
    (M.D.Q false false).eval M.five.t = M.lossAt M.five.t * M.oddAt M.five.t := by
  rw [M.lower_reading, M.five.zero _ _ (by decide) (by decide), zero_add]

theorem lower_h :
    (M.D.Q false false).eval (M.D.w 6) = (M.oddAt (M.D.w 6) + M.oddReading) * M.atH := by
  have he : (M.D.Q true false).eval (M.D.w 6) = (M.D.Q true true).eval (M.D.w 6) := by
    simp only [Data.Q, eval_add, eval_mul, M.ok.weak true 6 (by decide) (by decide) (by decide),
      zero_mul]
  rw [M.lower_reading, he, add_mul]
  change _ + M.atH * _ = _ + (M.upperSheet.eval (M.D.w 6) / M.atH) * M.atH
  rw [div_mul_cancel₀ _ M.atH_pos.ne']
  unfold upperSheet
  ring

theorem payment_pos {p : ℝ} (hp : M.D.w 7 ≤ p) : 0 < M.sixthPrice p := by
  have hx := M.five.right 6 (by decide) (by decide)
  have hm := M.six.left 6 (by decide) (by decide)
  have hy := (M.six.right 7 (by decide) (by decide)).trans_le hp
  have ha := (M.order_ab.trans M.sixth_order.1).trans M.order_vx
  have he := hx.trans (hm.trans hy)
  exact mul_pos (mul_pos (mul_pos (mul_pos
    (div_pos (M.five.pos.trans he) (M.five.pos.trans hx))
    (div_pos (sub_pos.mpr (ha.trans he)) (sub_pos.mpr (ha.trans hx))))
    (div_pos (sub_pos.mpr he) (sub_pos.mpr hx)))
    (div_pos (sub_pos.mpr hy) (sub_pos.mpr hm))) (pow_pos M.fourH.pos _)

theorem lower_cost {p : ℝ} (hp : M.D.w 7 ≤ p) (ht : p ≤ M.seven.t) :
    (M.D.Q false false).eval (M.D.w 6) <
      M.paymentAt p * M.oddAt M.five.t * M.atH := by
  have hx := M.five.right 6 (by decide) (by decide)
  have h₁ := M.odd_required hp ht
  rw [M.paid_identity] at h₁
  have hf := mul_le_mul_of_nonneg_left (M.width_positive.mono M.fourH.pos.le M.order_vx.le)
    M.lop.le
  have hb : M.oddReading < p ^ 4 / M.sixthPrice p * M.oddAt M.five.t := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (M.payment_pos hp), oddAt]
    linarith only [h₁, mul_le_mul_of_nonneg_right hf (pow_nonneg (M.ok.wpos 7 (by decide)
      (by decide) |>.le.trans hp) 4)]
  have hw := Pencil.width_decreasing _ M.width_positive.degree M.width_positive.coeff
    M.five.pos hx.le
  rw [div_le_div_iff₀ (pow_pos (M.five.pos.trans hx) _) (pow_pos M.five.pos _)] at hw
  have ha : M.oddAt (M.D.w 6) ≤ M.D.w 6 ^ 4 / M.five.t ^ 4 * M.oddAt M.five.t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos M.five.pos _), oddAt, oddAt]
    linarith only [mul_le_mul_of_nonneg_left hw M.lop.le]
  rw [M.lower_h, paymentAt, add_mul _ _ (M.oddAt M.five.t)]
  exact mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt ha hb) M.atH_pos

end
end SPR.N9.FreePin.Layout
