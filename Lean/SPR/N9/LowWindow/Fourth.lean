import SPR.N9.LowWindow.Map

/-!
# Pushing the fourth contact to the lower even root

Keep the two unit caps separate. The scaled price need not exceed one.
-/

noncomputable section
namespace SPR.N9.LowWindow

def Chart.fourth (v : Chart) := (1 + v.δ / (v.K - 1)) * (v.L - 1) / (v.h - 1)

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem low_eq : (chart M).G = G M (z M) := by
  have hz := RiseData.zp M
  change (1 - r M / z M) * (1 - s M / z M) /
    ((1 - c M / z M) * (1 - e M / z M)) = _
  simp only [one_sub_div hz.ne',div_mul_div_comm]
  rw [div_div_div_cancel_right₀ (mul_pos hz hz).ne']
  rfl

theorem fourth_eq : (chart M).fourth = RootFee.high M (z M) := by
  have hz := RiseData.zp M
  change (1 + (1 - P M / z M - R M / z M) / (K M / z M - 1)) *
    (l M / z M - 1) / (h M / z M - 1) = _
  simp only [one_sub_div hz.ne',div_sub_one hz.ne',← sub_div,
    div_div_div_cancel_right₀ hz.ne']
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hz.ne']
  rfl

theorem fourth :
    min 1 ((chart M).θ * min 1 (chart M).fourth) < (chart M).G := by
  rw [low_eq,fourth_eq]
  have hv := PeakChart.high_push (RootFee.gap M) (vi M) (zl M) (lk M) (lh M)
  have hh : (chart M).θ * min 1 (RootFee.high M (z M)) < G M (v M) :=
    (mul_lt_mul_of_pos_left hv (chart M).θp).trans (RootFee.at_v M)
  have ht : min 1 (G M (v M)) < G M (z M) :=
    PeakChart.low_push (rc M) (RiseData.cs M) (cv M) (ev M) (vi M)
  exact (min_le_min le_rfl hh.le).trans_lt ht

end SPR.N9.LowWindow
end
