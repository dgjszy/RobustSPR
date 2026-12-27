import SPR.N8.Reverse567.Front

/-!
# Eliminate the first odd root by concavity in y
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

theorem interior (A : Front) : 0 < A.T - A.f - A.y := by
  have hh : A.y < A.T-A.f := A.yt
  linarith only [hh]

theorem endId (A : Front) :
    (A.C + A.y) * (A.K - A.f - A.y) =
      A.C * (A.K - A.f) + A.y * (A.J - A.C) + A.y * (A.T - A.f - A.y) := by
  rw [A.kr]
  ring

include H

theorem Valid.left (hc : A.C ≤ A.J) :
    A.Q * (A.K - A.f) < A.B * (1 - A.μ) * A.V := by
  apply lt_of_mul_lt_mul_left _ A.rp.le
  have h₁ : A.C*(A.K-A.f) < (A.C+A.y)*(A.K-A.f-A.y) := by
    rw [A.endId]
    linarith only [mul_nonneg A.yp.le (sub_nonneg.mpr hc),mul_pos A.yp A.interior]
  rw [← mul_assoc, mul_comm A.R A.Q,A.qr']
  linarith only [H.z,mul_lt_mul_of_pos_left h₁ (add_pos zero_lt_one A.rp)]

theorem Valid.right (hc : A.J ≤ A.C) :
    (1 + A.R) * A.J * (A.B - A.f) < A.R * A.B * (1 - A.μ) * A.V := by
  have h₁ : A.J*(A.B-A.f) < (A.C+A.y)*(A.K-A.f-A.y) := by
    rw [A.endId,A.kr,A.bc]
    linarith only [mul_nonneg A.interior.le (sub_nonneg.mpr hc),mul_pos A.yp A.interior]
  linarith only [H.z,mul_lt_mul_of_pos_left h₁ (add_pos zero_lt_one A.rp)]

theorem Valid.weakA : 4 * A.C * A.e * A.J < A.B * A.μ * A.P * A.K := by
  apply lt_of_mul_lt_mul_right _ A.qp.le
  have h₁ : A.J*A.q < A.y*(A.K-A.f-A.y) := by
    rw [A.kr]
    linarith only [mul_lt_mul_of_pos_left A.qy A.jp,mul_pos A.yp A.interior]
  linarith only [H.a,mul_lt_mul_of_pos_left h₁
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) A.cp) A.ep)]

theorem Valid.strongA (hc : 1 ≤ A.J) :
    4 * A.C * A.e * (A.K - 1 - A.e) < A.B * A.μ * A.P * A.K := by
  apply lt_of_mul_lt_mul_right _ A.qp.le
  have h₁ : (A.K-1-A.e)*A.q < A.y*(A.K-A.f-A.y) := by
    have he : A.q < A.e := A.qe
    have hh : A.q < A.K-A.f-A.y := by
      linarith only [he,A.er,A.pp,hc,A.kr,A.interior]
    linarith only [mul_pos (sub_pos.mpr A.qy) (sub_pos.mpr hh),
      mul_pos A.qp (sub_pos.mpr A.f1),mul_pos A.qp (sub_pos.mpr he)]
  linarith only [H.a,mul_lt_mul_of_pos_left h₁
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) A.cp) A.ep)]

end Front

end
end SPR.N8.Reverse567
