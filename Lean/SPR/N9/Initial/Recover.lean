import SPR.N9.Initial.Cone

/-!
# Clearing the six excesses while keeping the shared factors symbolic
-/

namespace SPR.N9.Initial

noncomputable section


namespace Cone

def positive (x c T A n s : ℝ) :=
  (T - A) ^ 2 * (T + n) ^ 2 * (T + x) * (T - 1) * (T + 1 - s)-
    (T - c) * (T + 2 * n + x + c - 2 * A - s) * T ^ 5

set_option maxHeartbeats 1600000 in
-- First factor out each scale separately to keep the product small.
theorem clear (x c T A n s f : ℝ) :
    scaled (5 * x) f (c * f) (T * f) (A * (c * f + f)) (5 * n) (s * (5 + 5 * x)) (T - c) =
      125 * f ^ 7 * (c * f + f) ^ 2 * (5 + 5 * x) * positive x c T A n s - 1 := by
  simp only [scaled,N,Nat.cast_ofNat,Nat.cast_one,add_comm (5 * x) 5]
  generalize 5 + 5 * x = G
  generalize c * f + f = H
  rw [show T * f * H - A * H * f = (T - A) * f * H by ring,
    show 5 * (T * f) + 5 * n * f = 5 * f * (T + n) by ring,
    show 5 * (T * f) + 5 * x * f = 5 * f * (T + x) by ring,
    show T * f - f = f * (T - 1) by ring,
    show G * (T * f + f) - s * G * f = G * f * (T + 1 - s) by ring]
  unfold positive
  ring

end Cone

end
end SPR.N9.Initial

