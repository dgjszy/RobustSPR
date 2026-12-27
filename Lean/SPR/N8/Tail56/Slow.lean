import SPR.N8.Tail56.Scalar
import SPR.N8.Tail56.Good
import SPR.N8.Five.PairGain

/-!
# Transferring the quadratic chord in the slow branch
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem square_le (hn : 0 ≤ T.n) (h : T.fast = false) (hc : 0 < T.c) :
    T.c * T.χ ^ 2 ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.cp.le T.cz.le 2) hc.le).trans
  rw [(T.slow h).2.1,k,(T.slow h).1]
  have he := T.zp
  rw [show (1+(2-T.n)*(1-T.z)/T.z)*T.z^2 =
    T.z^2+(2-T.n)*(1-T.z)*T.z by field_simp]
  linarith only [sq_nonneg (1-T.z),mul_nonneg (mul_nonneg hn
    (sub_pos.mpr T.z1).le) T.zp.le]

theorem slow_bound (h : T.fast = false) (hc : 0 < T.c)
    {a b r : ℝ} (ha : a ≤ b) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : r ≤ (T.p - T.m) * b)
    (hl : (T.p - T.m) * a ≤ r) :
    T.c * T.gap * T.χ ^ 2 * max a 0 ≤ T.weight * r + T.gap * b := by
  have hh := T.gp
  have h₁ := max_le ha hb
  by_cases hn : T.n < 0
  · have hw : 1 ≤ T.weight := by
      rw [weight,(T.slow h).1]
      linarith only [mul_neg_of_neg_of_pos hn T.lp]
    have hh₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ T.cp.le T.cz.le 2) hc.le
    have hh₂ : T.c * T.χ ^ 2 ≤ 1 + (1 - T.z) := by
      apply hh₁.trans
      rw [(T.slow h).2.1,k,(T.slow h).1]
      have hz := T.zp
      rw [show (1+(2-T.n)*(1-T.z)/T.z)*T.z^2 =
        T.z^2+(2-T.n)*(1-T.z)*T.z by field_simp]
      linarith only [sq_nonneg (1-T.z), mul_le_mul_of_nonneg_right T.nn
        (mul_nonneg (sub_pos.mpr T.z1).le hz.le)]
    have hh₃ : T.gap * (1 - T.z) ≤ T.p - T.m := by
      have h₁' := mul_le_mul_of_nonneg_right
        (show T.gap ≤ T.p from sub_le_self _ T.op'.le) (sub_pos.mpr T.z1).le
      linarith only [h₁',T.zeq]
    have hh₄ : (T.p - T.m) * max a 0 ≤ r := by
      rw [mul_max_of_nonneg _ _ (sub_pos.mpr T.mp).le,mul_zero]
      exact max_le hl hr
    linarith only [mul_le_mul_of_nonneg_right hh₂
      (mul_nonneg hh.le (le_max_right a 0)),mul_le_mul_of_nonneg_right hh₃ (le_max_right a 0),
      mul_le_mul_of_nonneg_left h₁ hh.le,mul_le_mul_of_nonneg_right hw hr,hh₄]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ T.c*T.gap*T.χ^2 by positivity)
  apply h₂.trans
  rcases le_total 0 T.weight with ht|ht
  · linarith only [mul_nonneg ht hr,mul_le_mul_of_nonneg_right (T.square_le (le_of_not_gt hn) h hc)
      (mul_nonneg hh.le hb)]
  have h₃ : T.c ≤ 1 := by
    rw [T.power] at ht
    have hk : T.k ≤ 0 := by nlinarith only [ht,T.l1,T.lp]
    rw [(T.slow h).2.1]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hk (sub_pos.mpr T.z1).le) T.zp.le)
  have h₄ := (mul_le_of_le_one_left (sq_nonneg T.χ) h₃).trans
    (pow_le_pow_left₀ T.cp.le T.cz.le 2)
  have hw : -T.l ≤ T.weight := by
    rw [weight,(T.slow h).1]
    linarith only [mul_le_mul_of_nonneg_right T.n3 T.lp.le,T.l1]
  have hz : T.z^2 ≤ T.z := by nlinarith only [T.zp,T.z1]
  have hv : T.l*(T.p-T.m) = T.gap*(1-T.z) := by
    have := T.ph
    unfold l z
    field_simp
  linarith only [mul_le_mul_of_nonneg_right hw hr,mul_le_mul_of_nonneg_left hs T.lp.le,
    mul_le_mul_of_nonneg_right (h₄.trans hz) (mul_nonneg hh.le hb),
    congrArg (fun v => v*b) hv]

end Meter

end
end SPR.N8.Tail56
