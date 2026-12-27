import SPR.N9.Bend.LastChord

/-!
# Ending the normalized scalar comparison with one square
-/

namespace SPR.N9.Bend

noncomputable section


namespace Terminal

variable (P : Terminal)


def gapK := P.K - P.U - (1 - P.q)

theorem pay :
    2 * P.h * P.r * (P.h - P.r) < P.h * P.gapK := by
  have hk : 2 * P.h < P.K := by
    have he : P.h * (1 - P.q) < 1 - P.q := mul_lt_of_lt_one_left (sub_pos.mpr P.q1) P.h1
    linarith only [he,P.unit,P.large,P.gap]
  unfold gapK
  linarith only [P.payment,mul_lt_mul_of_pos_right hk (mul_pos P.rp P.hr),
    mul_lt_mul_of_pos_left P.gap P.hp]

theorem lower : 0 < P.gapK :=
  pos_of_mul_pos_right
    ((mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) P.hp) P.rp) P.hr).trans P.pay)
    P.hp.le

theorem upper : P.gapK * P.q ≤ (1 - P.q) * (P.h - 3 * P.r) := by
  have he : P.gapK * P.q ^ 2 =
      (1 - P.q) * (P.h * P.q - P.r * (P.q ^ 2 + P.q + 1)) := by
    unfold gapK
    have hd := P.diff
    unfold r at hd ⊢
    linarith only [hd]
  have hn := mul_nonneg (mul_pos (sub_pos.mpr P.q1) P.rp).le (sq_nonneg (1 - P.q))
  apply le_of_mul_le_mul_right _ P.qp
  linarith only [he,hn]

include P in
/-- The last system (1641) is impossible. The earlier substitution into this
system is a separate obligation. -/
theorem impossible : False := by
  have hp := pos_of_mul_pos_right ((mul_pos P.lower P.qp).trans_le P.upper)
    (sub_pos.mpr P.q1).le
  have hu : P.h * P.gapK < 2 * P.r * (P.h - 3 * P.r) := by
    apply lt_of_mul_lt_mul_right _ P.qp.le
    linarith only [mul_le_mul_of_nonneg_left P.upper P.hp.le,
      mul_lt_mul_of_pos_right P.small_gap hp]
  have he : P.h - 3 * P.r < P.h * (P.h - P.r) := by
    unfold r
    linarith only [sq_nonneg (1 - P.h),P.h1]
  linarith only [P.pay,hu,mul_lt_mul_of_pos_left he (mul_pos (by norm_num : (0 : ℝ) < 2) P.rp)]

end Terminal

end
end SPR.N9.Bend

