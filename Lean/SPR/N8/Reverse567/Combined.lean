import SPR.N8.Reverse567.Length

/-!
# Two consequences of retaining the same allocation μ
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

include H

theorem Valid.zGain : A.Q * (A.K - A.f) < A.B * (1 - A.μ) * A.V := H.left H.jc.le

theorem Valid.vGain : A.V * (1 - A.μ) < A.J + A.F - A.C * A.μ := by
  have hh := H.first
  rw [A.vk]
  linarith only [hh,A.bc,A.kr]

theorem Valid.one : 1 < A.L + A.J := by
  by_contra! hs
  have h₁ : 0 ≤ A.B*(1-A.J-A.F)+A.J-A.f := by
    have ha : 1+A.L < A.B := by linarith only [A.br,A.sr,A.rp]
    have hb : (1+A.L)*(1-A.J-A.L) ≤ A.B*(1-A.J-A.F) := by
      apply mul_le_mul ha.le (by linarith only [A.fl]) (by linarith only [hs]) A.bp.le
    apply nonneg_of_mul_nonneg_right _ (add_pos A.lp A.jp)
    have hc : 0 ≤ 1-(A.L+A.J)^2 := by
      nlinarith only [hs,add_pos A.lp A.jp]
    linarith only [A.cap,mul_le_mul_of_nonneg_left hb (add_pos A.lp A.jp).le,
      mul_nonneg A.lp.le hc]
  have h₂ : 2*(A.B-A.F) < A.K+A.B*A.μ := by
    apply lt_of_mul_lt_mul_left _ A.kp.le
    linarith only [sq_nonneg (A.K-(A.B-A.F)),mul_lt_mul_of_pos_left H.first A.bp,
      mul_pos A.bF A.fp]
  have h₃ : 0 < A.K-A.f-1+A.B*A.μ := by
    linarith only [h₂,A.fl,A.br,A.sr,A.rp,A.f1]
  have hz := H.zGain
  rw [A.qr] at hz
  linarith only [h₁,hz,mul_lt_mul_of_pos_left H.vGain A.bp,A.bc,A.kr,
    mul_pos A.cp h₃,mul_pos A.θp A.kf]

theorem Valid.positive (hf : A.F ≤ A.C) : A.θ < A.t := by
  have hs : A.B ≤ A.μ*A.V := by
    linarith only [H.second hf,mul_le_mul_of_nonneg_left
      (show A.K+A.F ≤ A.V by linarith only [hf,A.vk]) A.mp.le]
  have hb : (1-A.μ)*A.V < A.K-A.f := by
    linarith only [hs,A.vk,A.bc,A.tf]
  have hz := H.zGain
  have hq : A.Q < A.B := by
    apply lt_of_mul_lt_mul_right _ A.kf.le
    linarith only [hz,mul_lt_mul_of_pos_left hb A.bp]
  linarith only [hq,A.qr,A.bc,A.tt]

theorem Valid.tpos : 0 < A.t := by
  rcases le_or_gt A.F A.C with hf|hf
  · exact A.θp.trans (H.positive hf)
  · linarith only [A.tr,A.fl,hf,A.cr,A.rp]

theorem Valid.ltFour : A.t < 4 := by
  by_contra! ht
  have hl : 1 < A.L := by linarith only [A.tr,A.pp,ht]
  have h₀ : A.S < A.B := by linarith only [A.br,A.rp]
  have hr : 3*A.t < A.L*(A.L-1) := by
    linarith only [A.tr,A.pp,
      mul_nonneg (sub_nonneg.mpr (show 4 ≤ A.L by linarith only [ht,A.tr,A.pp])) A.lp.le]
  linarith only [H.b hl,mul_lt_mul_of_pos_left hr A.bp,
    mul_lt_mul_of_pos_right h₀ H.tpos,mul_pos (mul_pos A.sp H.tpos) (sub_pos.mpr A.mu)]

end Front

end
end SPR.N8.Reverse567
