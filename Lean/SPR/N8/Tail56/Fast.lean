import SPR.N8.Tail56.Scalar
import SPR.N8.Tail56.Good
import SPR.N8.Five.PairGain

/-!
# Transferring the quadratic chord in the fast branch
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem fast_bound (h : T.fast = true) (hc : 0 < T.c)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : T.z ^ 2 * a ≤ b) (hr : (T.p - T.m) * T.z * a ≤ r) :
    T.c * T.gap * T.χ ^ 2 * max a 0 ≤ T.weight * r + T.gap * b := by
  have hw : 0 ≤ T.weight := by
    rw [T.power]
    exact add_nonneg (mul_nonneg zero_le_two (sub_pos.mpr T.l1).le)
      (mul_nonneg (T.kpos h) T.lp.le)
  have ht := T.scalar hc le_rfl (show T.z-1+T.l ≤ T.l*T.z by
    linarith only [mul_pos (sub_pos.mpr T.z1) (sub_pos.mpr T.l1)])
  have hh : 0 ≤ T.weight*(T.p-T.m)+T.gap*T.z*(1-T.c) := by
    linarith only [mul_nonneg T.ph.le ht,congrArg (fun v => T.weight*v) T.zeq,
      congrArg (fun v => v*T.z*(1-T.c)) T.leq]
  rw [max_eq_left ha]
  linarith only [mul_nonneg hh (mul_nonneg T.zp.le ha),
    mul_le_mul_of_nonneg_left hr hw,mul_le_mul_of_nonneg_left hb T.gp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.cp.le T.cz.le 2)
      (mul_nonneg (mul_pos hc T.gp).le ha)]

def fastDiv (L : Twin.Pair) (t : ℝ) := L.val t/t^2

theorem fast_deriv (L : Twin.Pair) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fastDiv L) (2 * (L.m * t - L.p) / t ^ 3) t := by
  convert! (L.deriv t).fun_div ((hasDerivAt_id' t).fun_pow 2) (sq_pos_of_pos ht).ne' using 1
  unfold Twin.Pair.val Twin.quad
  field_simp
  ring

end Meter

end
end SPR.N8.Tail56
