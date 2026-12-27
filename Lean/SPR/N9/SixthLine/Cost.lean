import SPR.N9.LastOdd.Physical
import SPR.N9.Pencil.Width

/-!
# An odd width cost containing no derivative and no amplitude parameter

Read anywhere from the seventh weak root j to the eighth pin.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Terminal.Frame
variable (M : Layout)

def sixthPrice (t : ℝ) :=
  LastOdd.late M.low.t M.five.t (M.D.w 6) M.six.t t * M.fourH.t ^ 4

def atH := (M.D.w 6 - M.D.w 3) * (M.D.w 6 - M.D.w 5) * (M.D.w 7 - M.D.w 6)
def atV := (M.fourH.t - M.D.w 3) * (M.D.w 7 - M.fourH.t) * (M.D.w 5 - M.fourH.t)

theorem atH_pos : 0 < M.atH :=
  mul_pos (mul_pos (sub_pos.mpr (M.ok.mono 3 6 (by decide) (by decide) (by decide)))
    (sub_pos.mpr (M.ok.mono 5 6 (by decide) (by decide) (by decide))))
    (sub_pos.mpr (M.ok.mono 6 7 (by decide) (by decide) (by decide)))

theorem atV_pos : 0 < M.atV :=
  mul_pos (mul_pos (sub_pos.mpr (M.fourH.left 3 (by decide) (by decide)))
    (sub_pos.mpr (M.fourH.right 7 (by decide) (by decide))))
    (sub_pos.mpr (M.fourH.right 5 (by decide) (by decide)))

theorem odd_required {t : ℝ} (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) :
    M.sixthPrice t * M.oddReading < M.paid * t ^ 4 := by
  obtain ⟨_, _, ha, he, hv, hx, hk, hn, h₁, h₂, _⟩ := M.last_data
  have hv' := hv.trans (hx.trans hk)
  have hw := M.ok.after false true 0 6 (by decide) (by decide) (by decide) (by decide)
  have hw' := LastOdd.after_h (M.ok.top false true) (M.ok.zpos false true 0) hw ha
    (he.trans hv') hx hk hn h₁ (h₂.trans_le ht)
  unfold TrueGain.eval at hw'
  have hj := (M.fourH.right 7 (by decide) (by decide)).trans_le ht
  have hl := M.negative_lower hj.le hp
  rw [M.ok.edge_eval false true] at hl
  have hq := Pencil.width_decreasing _ M.width_positive.degree M.width_positive.coeff
    M.fourH.pos hj.le
  rw [div_le_div_iff₀ (pow_pos (M.fourH.pos.trans hj) _) (pow_pos M.fourH.pos _)] at hq
  rw [sixthPrice, M.paid_identity, M.odd_reading, M.ok.edge_eval false true (M.D.w 6)]
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hw'.trans hl) M.lop)
    (pow_pos M.fourH.pos 4), mul_le_mul_of_nonneg_left hq M.lop.le]

theorem odd_amount {t : ℝ} (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) :
    M.upperSheet.eval (M.D.w 6) * (M.sixthPrice t * M.atV) <
      (M.D.Q true false).eval M.fourH.t * (M.atH * t ^ 4) := by
  have ho := M.odd_required ht hp
  change M.sixthPrice t * (M.upperSheet.eval (M.D.w 6) / M.atH) < _ at ho
  have he : M.paid = (M.D.Q true false).eval M.fourH.t / M.atV := by
    rw [paid, profile, Earlier.fee, div_div]
    rfl
  rw [he, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_div_iff₀ M.atH_pos M.atV_pos] at ho
  linarith only [ho]

end
end SPR.N9.FreePin.Layout
