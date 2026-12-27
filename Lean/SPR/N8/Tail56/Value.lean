import SPR.N8.Tail56.Affine

/-!
# Strict positivity of the two-site interpolation remainder
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem endpoint (hc : 0 < T.c) {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    0 < T.finish a := by
  have hz := T.zp
  have ht := sub_pos.mpr hb
  cases h : T.fast
  · have he : T.finish a = (1-a)^2*(T.z*(1+T.c)) := by
      rw [finish,(T.slow h).2.2,(T.slow h).2.1,k]
      field_simp
      ring
    rw [he]
    positivity
  · have he : T.finish a = (1-a)^2*(2*T.z+T.k*(1-T.z))+
        2*a*(1-a)*T.k*(1-T.z)^2 := by
      rw [finish,(T.fast_eq h).2.2,(T.fast_eq h).2.1,k]
      field_simp
      ring
    rw [he]
    have := T.kpos h
    have := sub_pos.mpr T.z1
    positivity

theorem price (hc : 0 < T.c) {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (hd : 0 < 1 - T.z - T.l * (1 - a * T.z)) : 0 < T.value a := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr T.z1).le
  rw [T.affine]
  exact add_pos (mul_pos (T.beginning ha hb) hd) (mul_pos (T.endpoint hc ha hb) T.lp)

end Meter

end
end SPR.N8.Tail56
