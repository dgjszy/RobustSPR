import SPR.N8.Reverse567.Short

/-!
# In the long range the first reading implies a strict upper bound on μ
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

def D (A : Front) := A.C-1

theorem bd (A : Front) : A.B = 2 + A.t + A.D := by
  unfold D
  linarith only [A.tt,A.bc]

theorem rd (A : Front) : A.R = A.e + A.D := by
  unfold D
  linarith only [A.cr,A.er]

include H

theorem Valid.dp : 0 ≤ A.D := sub_nonneg.mpr H.long

theorem Valid.fc : A.F ≤ A.C := A.F1.le.trans H.long

theorem Valid.bp2 : 2 < A.B := by linarith only [H.dp,H.tpos,A.bd]

theorem Valid.diff : 0 < A.B - 2 * A.μ := by linarith only [H.bp2,A.mu]

theorem Valid.gain :
    A.B * A.μ * (A.t + A.D * A.μ) < (A.t - A.θ) * (A.B - 2 * A.μ) := by
  have h₀ : A.B- A.t + A.θ = A.Q := by linarith only [A.qr,A.bc,A.tt]
  have h₁ : A.B + A.D*A.μ < A.μ*A.V := by
    unfold D
    rw [A.vk]
    linarith only [H.second H.fc,mul_lt_mul_of_pos_right A.F1 A.mp]
  have h₂ : (A.t-A.θ-A.B*A.μ)*A.V+A.Q*(A.C+1) > 0 := by
    have hz := H.zGain
    have he := congrArg (fun t => t*A.V) h₀
    have hk := congrArg (fun t => A.Q*t) A.vk
    dsimp only at he hk
    linarith only [he,hk,hz,mul_lt_mul_of_pos_left A.f1 A.Qp]
  have h₃ : 0 < (A.t-A.θ-A.B*A.μ)*(A.B+A.D*A.μ)+A.Q*(A.C+1)*A.μ := by
    rcases le_or_gt 0 (A.t-A.θ-A.B*A.μ) with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h (add_nonneg A.bp.le
        (mul_nonneg H.dp A.mp.le))) (mul_pos (mul_pos A.Qp (add_pos A.cp zero_lt_one)) A.mp)
    · linarith only [mul_lt_mul_of_neg_left h₁ h,mul_pos h₂ A.mp]
  rw [← h₀,D] at h₃
  unfold D
  have he := congrArg (fun t => A.B*A.μ*t) (show A.C+1 = A.B-A.t by
    linarith only [A.tt,A.bc])
  dsimp only at he
  linarith only [h₃,he]

theorem Valid.slack :
    A.θ * (A.B - 2 * A.μ) + A.B * A.D * A.μ ^ 2 < A.t * (A.B - (A.B + 2) * A.μ) := by
  linarith only [H.gain]

theorem Valid.limit : (A.B + 2) * A.μ < A.B := by
  apply lt_of_mul_lt_mul_left _ H.tpos.le
  linarith only [H.slack,mul_pos A.θp H.diff,
    mul_nonneg (mul_nonneg A.bp.le H.dp) (sq_nonneg A.μ)]

theorem Valid.kLarge : A.B + 1 < A.K := by
  apply lt_of_mul_lt_mul_left _ A.mp.le
  linarith only [H.limit,H.second H.fc,mul_lt_mul_of_pos_left A.F1 A.mp]

theorem Valid.floor :
    4 * A.C * A.e * (2 + A.D - A.e) < A.μ * A.P * A.B * (3 + A.D) := by
  have hu := H.strongA (H.long.trans H.jc.le)
  have hv : (2+A.D-A.e)*A.K < (A.K-1-A.e)*(3+A.D) := by
    have hs : 3+A.D < A.K := by linarith only [H.kLarge,A.bd,H.tpos]
    linarith only [hs,mul_lt_mul_of_pos_left hs A.ep]
  apply lt_of_mul_lt_mul_right _ A.kp.le
  linarith only [mul_lt_mul_of_pos_right hu (add_pos_of_pos_of_nonneg
    (by norm_num : (0:ℝ) < 3) H.dp),mul_lt_mul_of_pos_left hv (mul_pos A.cp A.ep)]

end Front

end
end SPR.N8.Reverse567
