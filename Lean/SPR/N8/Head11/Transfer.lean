import Mathlib.Tactic

/-!
# A decreasing normalized secant of a quadratic with negative roots

Using the value at the right endpoint avoids a mean-value argument.
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

variable {a b u v y N m q : ℝ}

def poly (m q z : ℝ) := z^2-2*m*z+q

theorem transfer (ha : 0 < a) (hab : a < b) (hu : b < u) (hv : u < v)
    (hy : v < y) (hn : y < N) (hm : m < 0) (hq : q < m ^ 2) (hp : 0 < q)
    (he : poly m q b * (y - b) * (N - a) < poly m q a * (y - a) * (N - b)) :
    poly m q v * (y - v) * (N - u) < poly m q u * (y - u) * (N - v) := by
  have h₁ : (a+b-2*m)*(y-b)*(N-a) < poly m q a*(N-y) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hab).le
    unfold poly at *
    linarith only [he]
  have hb := ha.trans hab
  have h₂ : (u+v-2*m)*poly m q a < (a+b-2*m)*poly m q v := by
    have ht : 0 < (a+b-2*m)*(v+a-2*m)-2*poly m q a := by
      unfold poly
      linarith only [hq,sq_pos_of_neg hm,mul_pos ha (sub_pos.mpr (hab.trans (hu.trans hv))),
        mul_pos (neg_pos.mpr hm) ha,mul_pos (neg_pos.mpr hm) (ha.trans (hab.trans (hu.trans hv))),
        mul_pos hb (show 0 < v+a-2*m by linarith)]
    have h₃ : 0 < poly m q a := by
      unfold poly
      linarith only [hp,mul_neg_of_neg_of_pos hm ha,sq_nonneg a]
    have hl := mul_pos (sub_pos.mpr (hab.trans (hu.trans hv))) ht
    have hf := mul_pos (add_pos (sub_pos.mpr hv) (sub_pos.mpr hab)) h₃
    unfold poly at *
    linarith only [hl,hf]
  have h₃ : 0 < poly m q a := by
    unfold poly
    linarith only [hp,mul_neg_of_neg_of_pos hm ha,sq_nonneg a]
  have h₄ : 0 < poly m q v := by
    unfold poly
    linarith only [hp,mul_neg_of_neg_of_pos hm ((hb.trans hu).trans hv),sq_nonneg v]
  have h₅ : (u+v-2*m)*(y-u)*(N-v) < poly m q v*(N-y) := by
    apply lt_of_mul_lt_mul_left _ h₃.le
    have hl : (y-u)*(N-v) ≤ (y-b)*(N-a) :=
      mul_le_mul (sub_le_sub_left hu.le _) (sub_le_sub_left (hab.trans (hu.trans hv)).le _)
        (sub_pos.mpr (hy.trans hn)).le (sub_pos.mpr (hu.trans (hv.trans hy))).le
    linarith only [mul_lt_mul_of_pos_right h₂ (mul_pos (sub_pos.mpr (hv.trans hy))
      (sub_pos.mpr (hy.trans hn))),mul_lt_mul_of_pos_right h₁ h₄,
      mul_le_mul_of_nonneg_left hl (mul_pos (show 0 < a+b-2*m by linarith) h₄).le]
  unfold poly at *
  linarith only [mul_lt_mul_of_pos_left h₅ (sub_pos.mpr hv)]

end
end SPR.N8.Head11
