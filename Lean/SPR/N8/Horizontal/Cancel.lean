import Mathlib.Tactic

/-!
# Cross multiplication for the two physical windows

The two quartics and the spectrum use the same denominator powers.
No sign assumption on the individual transformed factors is needed.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


theorem scale_window {z t m n X Y x y u v a b L T : ℝ}
    (hz : 0 < z) (ht : 0 < t) (hp : 0 < a)
    (hX : z ^ 4 * X = x * L) (hY : t ^ 4 * Y = y * T)
    (ha : a = b * x * y) (hu : z ^ 8 * u = a * v)
    (h : b * X * Y * m < u * n) :
    L * T * (z ^ 4 * m) < v * (t ^ 4 * n) := by
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ = z^4*(t^4*(b*X*Y))*z^4*m := by
      rw [ha]
      calc
        _ = b*(x*L)*(y*T)*z^4*m := by ac_rfl
        _ = _ := by rw [← hX,← hY]; ac_rfl
    _ = z^8*t^4*(b*X*Y*m) := by rw [show (8:ℕ) = 4+4 by rfl,pow_add]; ac_rfl
    _ < z^8*t^4*(u*n) := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [← mul_assoc a,← hu]; ac_rfl

end
end SPR.N8.Horizontal
