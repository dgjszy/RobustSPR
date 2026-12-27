import SPR.N9.Slant.Eliminant
import SPR.N9.Slant.Scalar

/-!
# The mixed-cube certificate before restoring the physical variables
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

namespace Test

theorem evaluated {h u t V z : ℝ} (hp : 0 ≤ h) (h1 : h < 1) (up : 0 ≤ u)
    (u1 : u < 1) (tp : 0 ≤ t) (t1 : t < 1) (vp : 0 ≤ V) (zp : 0 ≤ z) :
    0 ≤ form h u t V z :=
  SPR.N8.Slope.Mixed.sound checked hp h1 up u1 tp t1 vp zp

/-- The expression before removing the two common scales. -/
def result (h t x n a w D H L E : ℝ) :=
  let A := n + x
  let B := n * x
  let M := (2 * A + D) * H + h * L
  let J := 36 * ((2 * B - A - h * B) * H - L + M) * a ^ 2 - 36 * (1 - h) * x * (a * M - x * H)+
    E * H * (9 * (t * a - w) ^ 2 + 12 * (2 * t * a + w) * t * a - (2 * t * a + 4 * w) ^ 2)
  let J₁ := 12 * (2 * t * a + w) * E + 36 * (a * (1 + A + h * B) - (1 - h) * x)
  let P := 2 * (n * a - w) * (x * a - w) * (w + t * a) * w * H-
    4 * w * (x - w) * (a * M - (x + w) * H) * (a + w)
  let P₁ := (n * a - w) * (x * a - w) * (w + t * a) + 4 * w * (x - w) * (a + w)
  J * P₁ + P * J₁

set_option maxHeartbeats 2000000 in
-- The common factors are kept as indeterminates.
theorem packed (h t x n a w k D G : ℝ) (hk : x = a * k) :
    result h t x n a (a * w) (delta h n x) (a ^ 2 * G) (a ^ 2 * G * D) (big h n x) =
      a ^ 7 * G * total h t n x w k D := by
  unfold result total early late fee gain M
  generalize delta h n x = Δ
  generalize big h n x = E
  rw [hk]
  ring

end Test

end
end SPR.N9.Slant

