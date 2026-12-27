import SPR.N8.Tail56.Scalar

/-!
# The two affine endpoint tests, without division by the interpolation gap
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

def value (a : ℝ) := T.weight-2*T.c*T.z*a+
  2 * T.c * (2 - T.n) * a * (1 - T.z - T.l * (1 - a * T.z)) + T.d * T.z * T.l * a ^ 2

def start (a : ℝ) := 2-2*T.c*T.z*a+2*T.c*(2-T.n)*a*(1-T.z)

def finish (a : ℝ) :=
  (2 - 2 * T.c * T.z * a) * (1 - a * T.z) + (1 - T.z) * (T.d * T.z * a ^ 2 - T.N)

theorem affine (a : ℝ) :
    T.value a * (1 - T.z) =
      T.start a * (1 - T.z - T.l * (1 - a * T.z)) + T.finish a * T.l := by
  unfold start value finish weight
  ring

theorem beginning {a : ℝ} (ha : 0 < a) (hb : a < 1) : 0 < T.start a := by
  have hz := T.zp
  cases h : T.fast
  · have hh : T.start a = 2-2*a*T.z+2*a*(T.k*(1-T.z))^2/T.z := by
      rw [start,(T.slow h).2.1,k,(T.slow h).1]
      field_simp
      ring
    rw [hh]
    exact add_pos_of_pos_of_nonneg (by nlinarith only [hb,mul_lt_mul_of_pos_left T.z1 ha])
      (by positivity)
  · have hh : T.start a = 2-2*a+2*a*(T.k*(1-T.z))^2 := by
      rw [start,(T.fast_eq h).2.1,k,(T.fast_eq h).1]
      ring
    rw [hh]
    exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)

end Meter

end
end SPR.N8.Tail56
