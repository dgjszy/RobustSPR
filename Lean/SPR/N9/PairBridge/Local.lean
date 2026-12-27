import SPR.N9.PairBridge.Short

/-!
# Both physical Newton fees in the short-distance region
-/
namespace SPR.N9.PairBridge
noncomputable section

open Polynomial SecPair PairJet TwinFee RightEven RightPair

namespace Desk

variable (P : Frame)

theorem area_bound {D : ℝ[X]} {ξ K : ℝ} (hd : P.d = 1)
    (h : OddData P D ξ K (area P)) : P.g^3 ≤ area P := by
  have g := gp P
  have h₀ := h.dominates g
  have ha : 0 < area P :=
    mul_pos (ap P) (sub_pos.mpr ((P.gp.trans P.lt).trans P.qW))
  have hu : P.g - K ≤ 1 := by unfold Frame.d at hd; linarith only [hd,h.mid]
  have he := mul_le_mul (sub_le_self P.g h.low.le) hu (sub_pos.mpr h.high).le g.le
  apply le_of_mul_le_mul_left _ g
  linarith only [h₀,h.cap,mul_le_mul_of_nonneg_right he ha.le]

theorem low_eq (hd : P.d = 1) :
    low P.h (1 + b P) P.L P.M (P.g - 1) = P.h * P.L * P.aggregate := by
  have hi : P.g - 1 = P.i := by unfold Frame.d at hd; linarith only [hd]
  rw [low,step P hd,hi,Frame.aggregate,Frame.c',Frame.c,hd,middle,one_mul]

theorem short {τ : ℝ} (hd : P.d = 1) (hs : b P ≤ 1 / 16) (hf : P.g^3 ≤ area P)
    (he : e P = (1 - P.h)^2 / (2 * (P.g - P.h) - (P.g - 1))) :
    Cover P (upper P (area P)) τ := by
  have hm : 1 ≤ P.M := by
    unfold Frame.M
    unfold Frame.d at hd
    linarith only [hd,P.gp,P.pN,P.Nδ]
  have ht : P.L + 1 = P.M + P.h := by
    unfold Frame.L Frame.M Frame.h
    unfold Frame.d at hd
    linarith only [hd]
  have hl : P.L ≤ P.M := by unfold Frame.L Frame.M; linarith only [P.iY]
  have hg := atLeast P hd
  have hc := first_cap hg (bp P) P.hp.le
  rw [bs P] at hc
  have hc' := second_cap hg (bp P) P.hp hm P.Lp ht hl
  rw [low_eq P hd] at hc'
  nth_rw 1 [step P hd] at hc'
  have hm' : 1 + b P - e P = P.q - P.m := by
    rw [step P hd]
    unfold Frame.V e
    ring
  right
  constructor
  · apply small_pay P hd hs hf he le_rfl zero_le_one P.base _ P.qp hc
    rw [TwinFee.cost,bs P,hm',zero_div,add_zero]
    rfl
  apply small_pay P hd hs hf he zero_le_one le_rfl P.more _ (mul_pos P.Vp
    (mul_pos (mul_pos P.hp P.Lp) P.ap)) hc'
  rw [TwinFee.cost,bs P,hm',step P hd,Frame.k₁,Frame.k₀]
  ring

end Desk

end
end SPR.N9.PairBridge
