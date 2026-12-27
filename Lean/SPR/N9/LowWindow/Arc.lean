import SPR.N9.LowWindow.Pole

/-!
# Reading the fifth contact in the low window

The pole estimate bounds the high contribution. In the low contribution
we may increase the contact abscissa up to the next weak root.
-/

noncomputable section
namespace SPR.N9.LowWindow

theorem scale_arc {a b d T V : ℝ} (hd : 0 < d) (hb : b = d - a)
    (hh : a < d * V + b * T) : a / d < V + (1 - a / d) * T := by
  rw [one_sub_div hd.ne',div_mul_eq_mul_div,← hb,← sub_lt_iff_lt_add,
    ← sub_div,div_lt_iff₀ hd]
  linarith only [hh]

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem arc :
    (chart M).t < (chart M).W * (((chart M).L - (chart M).s) / ((chart M).L - (chart M).c)) +
      (1 - (chart M).t) * ((chart M).d * (chart M).S / (chart M).pair) := by
  have hw := (chart M).Wp
  have ht := sub_pos.mpr (chart M).tu
  rw [weak] at hw ⊢
  rw [target] at ht ⊢
  have ha : SecantCap.target M < SecantCap.share M * ((f M - s M) / (f M - c M)) +
      (1 - SecantCap.target M) * PeakArc.amount M :=
    scale_arc (sub_pos.mpr (RootFee.ze M)) (by ring) (PeakArc.record M)
  have hf := (RiseData.cs M).trans ((sv M).trans (vf M))
  have hd : (f M - s M) / (f M - c M) < (l M - s M) / (l M - c M) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hf) (sub_pos.mpr (hf.trans (fl M)))]
    linarith only [mul_pos (sub_pos.mpr (RiseData.cs M)) (sub_pos.mpr (fl M))]
  have he : ((chart M).L - (chart M).s) / ((chart M).L - (chart M).c) =
      (l M - s M) / (l M - c M) := by
    change (l M / z M - s M / z M) / (l M / z M - c M / z M) = _
    rw [← sub_div,← sub_div,div_div_div_cancel_right₀ (RiseData.zp M).ne']
  rw [he]
  exact ha.trans_le (add_le_add (mul_le_mul_of_nonneg_left hd.le hw.le)
    (mul_le_mul_of_nonneg_left (payment M) ht.le))

end SPR.N9.LowWindow
end
