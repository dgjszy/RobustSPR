import SPR.N9.EndProduct.Odd

/-!
# Strict displacement between the two final odd roots
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem jump {η ξ i A B L N W o : ℝ} (hp : 0 < η) (hx : η < ξ)
    (hi : i < A) (ha : ξ < A) (hb : A < B) (hn : B < N) (hw : N < W)
    (he : B^3*((W-η)*(W-B)*(W-L)*(o-W)) ≤ W^3*((B-ξ)*(B-A)*(N-B)*(W-B))) :
    B^2*(W-L)*(o-W) < W^2*(B-i)*(N-B) := by
  have h₁ := hp.trans (hx.trans (ha.trans hb))
  have h₂ := hn.trans hw
  have h₃ := h₁.trans h₂
  have h₄ := sub_pos.mpr (hx.trans ((ha.trans hb).trans h₂))
  have h₅ := sub_pos.mpr h₂
  have hk : W*(B-ξ) < B*(W-η) := by
    linarith only [mul_pos h₃ (sub_pos.mpr hx),mul_pos hp h₅]
  have hh := mul_lt_mul_of_pos_left
    (mul_lt_mul hk (sub_lt_sub_left hi B).le (sub_pos.mpr hb) (mul_pos h₁ h₄).le)
    (mul_pos (mul_pos (sq_pos_of_pos h₃) (sub_pos.mpr hn)) h₅)
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos h₁ h₄) h₅).le
  linarith only [he,hh]

theorem displacement :
    (M.B-M.a)^2*(M.W-M.L)*(M.o-M.W) <
    (M.W-M.a)^2*(M.B-M.i)*(M.N-M.B) := by
  have he := third_power M.cubic_shift M.shift_positive (sub_pos.mpr M.aB)
    (sub_lt_sub_right (M.BN.trans M.NW) M.a)
  have hw : M.shift.eval (M.W-M.a) =
      (M.W-M.η)*(M.W-M.B)*(M.W-M.L)*(M.o-M.W) := by
    rw [M.eval_shift,M.H_high,M.H_low,sub_self,mul_zero,zero_sub,← neg_sub M.W M.o,
      mul_neg]
  simp only [hw,M.shift_B,← neg_sub M.N M.B,← neg_sub M.W M.B,mul_neg,mul_neg,neg_mul,neg_neg] at he
  have hh := jump (sub_pos.mpr M.aη) (sub_lt_sub_right M.ηξ M.a)
    (sub_lt_sub_right M.iA M.a) (sub_lt_sub_right M.ξA M.a) (sub_lt_sub_right M.AB M.a)
    (sub_lt_sub_right M.BN M.a) (sub_lt_sub_right M.NW M.a)
    (o := M.o-M.a) (L := M.L-M.a)
  simp only [sub_sub_sub_cancel_right] at hh
  exact hh he

end
end SPR.N9.LastSeven.Face
