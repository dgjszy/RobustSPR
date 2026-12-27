import SPR.N8.Bracket33.Sum

/-!
# Scaling a two - pole function and reading the last two signs
-/

namespace SPR.N8.Tail33

noncomputable section

/-- The poles and coefficient, before checking the secant signs. -/
structure Trial (R : Frame) where
  L : ℝ
  c : ℝ
  cp : 0 < c
  qL : R.q < L

namespace Trial

variable {R : Frame} (T : Trial R)

def J (t : ℝ) := T.c * ((R.d - t) * (R.j - t)) / ((R.h - t) * (T.L - t))

theorem cancel {t : ℝ} (hh : R.h ≠ t) (e : ℝ) :
    dividend R.h e T.c R.d R.j T.L t = (R.h - t) * (e - t - T.J t) := by
  have h := sub_ne_zero.mpr hh
  unfold dividend J
  rw [mul_sub (R.h - t) (e - t), mul_comm (R.h - t) (T.L - t), div_mul_eq_div_div,
    mul_div_cancel₀ _ h]

/-- The intercept need not be a given root. -/
def toTest (H : Valid R) (e : ℝ) (hp : T.J R.p < e - R.p)
    (hq : e - R.q < T.J R.q) : Test R where
  L := T.L
  c := T.c
  e := e
  cp := T.cp
  qL := T.qL
  atP := by
    rw [T.cancel H.hpt.ne]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr H.hpt) (sub_pos.mpr hp)
  atQ := by
    rw [T.cancel H.hq.ne]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr H.hq) (sub_neg.mpr hq)

end Trial

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem last_p {x : ℝ} (hx : (1 : ℝ) ≤ x) :
    x * (R.γ - R.p) * ((R.δ - R.p) / (R.N - R.p)) < R.γ - R.p := by
  have h : 1 < (R.δ - R.p) / (R.N - R.p) :=
    (one_lt_div (sub_pos.mpr H.pN)).mpr (sub_lt_sub_right H.Nd _)
  have he := h.trans_le (le_mul_of_one_le_left (one_pos.trans h).le hx)
  have ha := mul_lt_mul_of_neg_right he (sub_neg.mpr H.γpt)
  linarith only [ha]

theorem last_q :
    R.γ - R.q < 1 * (R.γ - R.q) * ((R.δ - R.q) / (R.N - R.q)) := by
  rw [one_mul]
  have h : (R.δ - R.q) / (R.N - R.q) < 1 := by
    rw [div_lt_iff_of_neg (sub_neg.mpr (H.Nd.trans H.dq)), one_mul]
    exact sub_lt_sub_right H.Nd _
  simpa using mul_lt_mul_of_neg_left h (sub_neg.mpr H.γq)

end Valid

end
end SPR.N8.Tail33
