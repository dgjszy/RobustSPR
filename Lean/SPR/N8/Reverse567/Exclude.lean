import SPR.N8.Reverse567.Extend

/-!
# The last long strip contradicts the third row
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

def u (A : Front) := 2*(3+2*A.t)
def v (A : Front) := 9*(6+2*A.t)

include H

theorem Valid.up : 0 < A.u := by
  have hp := H.tpos
  unfold u
  positivity

theorem Valid.vp : 0 < A.v := by
  have hp := H.tpos
  unfold v
  positivity

theorem Valid.lower : A.B * A.u < A.v * A.μ := by
  have ht := H.above
  have hp := H.tpos
  have hl : 2*A.t < 3*(A.L-1) := by linarith only [ht,A.tr,A.er]
  have hs : (3+2*A.t)*A.S < (6+2*A.t)*A.L := by
    rw [A.sr]
    linarith only [hl]
  have hh := H.b (by linarith only [hl,hp])
  apply lt_of_mul_lt_mul_right _ (mul_pos A.sp hp).le
  unfold u v
  linarith only [mul_lt_mul_of_pos_right hh (show 0 < 6+2*A.t by positivity),
    mul_lt_mul_of_pos_right hl (mul_pos (mul_pos A.bp A.lp)
      (show 0 < 6+2*A.t by positivity)),mul_lt_mul_of_pos_right hs (mul_pos A.bp hp)]

theorem Valid.three : A.t < 3 := by
  have h₁ : (A.B+2)*A.u < A.v := by
    apply lt_of_mul_lt_mul_right _ A.bp.le
    linarith only [mul_lt_mul_of_pos_right H.lower (add_pos A.bp
      (by norm_num : (0:ℝ) < 2)),mul_lt_mul_of_pos_left H.limit H.vp]
  have h₂ : (4+A.t)*A.u < A.v := by
    linarith only [h₁,mul_le_mul_of_nonneg_right
      (show 4+A.t ≤ A.B+2 by linarith only [H.dp,A.bd]) H.up.le]
  unfold u v at h₂
  by_contra! ht
  linarith only [h₂,mul_nonneg (sub_nonneg.mpr ht) H.tpos.le,ht]

theorem Valid.payment :
    (3 - A.t) * A.B ^ 2 < A.t * (A.B - (A.B + 2) * A.μ) * (3 * A.D + A.t) * (A.B + 2) := by
  have hp := H.tpos
  have hd := H.dp
  have h₁ : 3-A.t < A.θ*(3*A.D+A.t) := by
    have hb : A.θ*(A.e+A.D) = A.P := by rw [← A.rd,A.θr]
    linarith only [hb,A.er,H.above,mul_lt_mul_of_pos_left H.above A.θp]
  have h₂ : A.θ*(A.B-2*A.μ) < A.t*(A.B-(A.B+2)*A.μ) := by
    linarith only [H.slack,mul_nonneg (mul_nonneg A.bp.le hd) (sq_nonneg A.μ)]
  have h₃ : A.B^2 < (A.B+2)*(A.B-2*A.μ) := by linarith only [H.limit]
  have h₄ := mul_lt_mul_of_pos h₁ h₃ (sub_pos.mpr H.three)
    (mul_pos (by linarith only [A.bp]) H.diff)
  have h₅ := mul_lt_mul_of_pos_right h₂
    (mul_pos (show 0 < 3*A.D+A.t by positivity) (by linarith only [A.bp] : 0 < A.B+2))
  linarith only [h₄,h₅]

/-- No normalized three-row data can realize the strict price reversal. -/
theorem Valid.exclude : False := by
  have he := signLongHigh H.tpos H.three H.dp
  dsimp only [longHigh] at he
  rw [← A.bd,mul_comm (2 : ℝ) (A.B+2),mul_assoc (A.B+2)] at he
  change 0 ≤ A.t*((A.B+2)*A.u-A.v)*(3*A.D+A.t)*(A.B+2) +
    A.v*(3-A.t)*A.B at he
  have hp := H.tpos
  have hd := H.dp
  have hb := A.bp
  have hl := mul_lt_mul_of_pos_right H.lower
    (show 0 < A.t*(3*A.D+A.t)*(A.B+2)^2 by positivity)
  linarith only [hl,mul_nonneg hb.le he,mul_lt_mul_of_pos_left H.payment H.vp]

end Front

end
end SPR.N8.Reverse567
