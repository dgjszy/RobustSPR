import SPR.N9.Quartic115.Width

/-!
# The normalized difference is the actual lower sheet
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

def lowerCost (t : ℝ) := M.factor * (M.moved L).S t

theorem lower_eval (t : ℝ) :
    M.fee true * M.lowerCost L t = (M.D.Q true false).eval (t+M.pivot) := by
  rw [M.leftSheet L,lowerCost,← mul_assoc,M.factor_fee]

theorem lower_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ M.lowerCost L t := by
  apply nonneg_of_mul_nonneg_right _ (M.fee_pos true)
  rw [M.lower_eval]
  exact (M.ok.sheet true false).nonneg _ (add_nonneg ht M.pivot_pos.le)

theorem lower_origin : 0 < M.lowerCost L 0 := by
  let D := M.moved L
  have hp := D.αp
  have hi := hp.trans (D.ατ.trans D.τi)
  have hs := hp.trans (D.ατ.trans (D.τb.trans (D.bc.trans D.cs)))
  have hk := hp.trans (D.ατ.trans (D.τx.trans (D.xβ.trans D.βk)))
  have hh := hp.trans (D.ατ.trans (D.τx.trans (D.xβ.trans D.βh)))
  have hn := hk.trans (D.kγ.trans (D.γν.trans (D.νδ.trans D.δn)))
  have hl := hh.trans (D.hν.trans (D.νδ.trans D.δl))
  have hr := hp.trans (D.ατ.trans D.τr)
  change 0 < M.factor * D.S 0
  simp only [Twelve.Frame.S,Twelve.Frame.weak,Twelve.Frame.low,Twelve.Frame.odd,
    zero_mul,mul_zero,add_zero,zero_sub,neg_mul,mul_neg,neg_neg]
  have := M.factor_pos
  positivity

theorem scale_odds : M.factor*M.odds false = M.odds true := by
  apply mul_left_cancel₀ (M.fee_pos true).ne'
  rw [← mul_assoc,M.factor_fee,odds,odds,mul_div_cancel₀ _ (M.fee_pos false).ne',
    mul_div_cancel₀ _ (M.fee_pos true).ne']

theorem lower_exact (hv : (M.moved L).Live) (t : ℝ) :
    M.lowerCost L t = (M.moved L).P t - (M.moved L).weak t * M.even t := by
  rw [M.split_even L,hv.upper,lowerCost,Twelve.Frame.S,mul_add,← mul_assoc M.factor
    (M.moved L).g]
  have he : M.factor*(M.moved L).g = (M.moved L).p := M.scale_odds
  rw [he]
  ring

end
end SPR.N9.FreePin.Layout
