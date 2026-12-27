import SPR.N9.Fifth115.Single

/-!
# Read the other true endpoint at the second fourth-cell mark
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

def fifthScale := M.lead false false / M.lead false true

theorem fifthScale_pos : 0 < M.fifthScale := div_pos (M.lead_pos _ _) (M.lead_pos _ _)

theorem scale_fifth :
    M.fee false * (M.odds false*M.fifthScale) = M.lo*M.lead false false := by
  rw [← mul_assoc,odds,mul_div_cancel₀ _ (M.fee_pos false).ne',mul_assoc,fifthScale,
    mul_div_cancel₀ _ (M.lead_pos false true).ne']

theorem at_fourH : (M.sheet false false).eval M.v = 0 := by
  rw [sheet,taylor_eval,v,sub_add_cancel]
  exact M.fourH.zero _ _ (by decide) (by decide)

def realFifth (L : Twin.Pair) : (M.moved L).Fifth where
  v := M.v-M.ω
  ε := -M.ω
  ξ := M.ξ-M.ω
  u := M.K-M.ω
  N := M.N-M.ω
  θ := M.fifthScale
  θp := M.fifthScale_pos
  e0 := neg_neg_of_pos M.origin
  ex := sub_lt_sub_right M.ηξ _
  xp := sub_lt_sub_right M.ξπ _
  iu := sub_lt_sub_right M.iK _
  uv := sub_lt_sub_right M.Kv _
  sv := sub_lt_sub_right (M.su.trans (M.ui.trans (M.iK.trans M.Kv))) _
  vd := sub_lt_sub_right M.vd _
  vn := sub_lt_sub_right (M.ny.trans (M.yj.trans (M.jp.trans M.pN))) _
  nN := sub_lt_sub_right (M.Nδ.trans M.δO) _
  actual := by
    have he := M.at_fourH
    rw [M.corner,eval_add,eval_mul,eval_mul,M.toFrame.low,M.Hplus,M.toFrame.high,
      M.partF,add_comm] at he
    apply mul_left_cancel₀ (M.fee_pos false).ne'
    rw [mul_zero,mul_add,← mul_assoc (M.fee false) (_*_)]
    change _ + M.fee false*(M.odds false*M.fifthScale)*_ = 0
    rw [M.scale_fifth]
    refine Eq.trans ?_ he
    simp only [Twelve.Frame.weak,Twelve.Frame.low,moved,fee,sub_sub_sub_cancel_right,
      sub_neg_eq_add,show M.fourH.t-M.D.z false true 0+M.ω = M.v by unfold ω v; ring,
      mul_left_comm,mul_assoc,mul_comm]

end
end SPR.N9.FreePin.Layout
