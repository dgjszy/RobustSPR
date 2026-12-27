import SPR.N9.Variance.Squares
import Mathlib.Tactic.LinearCombination

/-!
# A free final node in the four-node inequality

The coefficient at the first node can have either sign after removing
the leading price. It is constant after multiplication by the first
distance, while the two remaining contributions decrease.
-/

namespace SPR.N9.Variance

noncomputable section

/-- The sum of the four quadratic weights with the prescribed node order.
The denominator of each summand is the absolute product of the three gaps. -/
def four (a b u v A B U V T : ℝ) :=
  A * (a - T) ^ 2 / ((b - a) * (u - a) * (v - a)) +
  B * (b - T) ^ 2 / ((b - a) * (u - b) * (v - b)) +
  U * (u - T) ^ 2 / ((u - a) * (u - b) * (v - u)) +
  V * (v - T) ^ 2 / ((v - a) * (v - b) * (v - u))

/-- The four prices, retaining the two different high-root losses. -/
def price (a b x u v i p z T : ℝ) :=
  four a b u v (p * (b - a) * a / (a - p * x / i * b))
    (b * (i - b) / (x - b) * (1 - z * b / i))
    (u * (i - u) / (u - b) * (1 - z * u / i)) (p * (v - x)) T

variable {a b x u v i : ℝ}

private theorem last_split (hab : a < b) (hbu : b < u) (huv : u < v)
    (x T : ℝ) :
    (v - x) * (v - T) ^ 2 / ((v - b) * (v - u)) =
      (v - a) + (a - x) * ((a - T) ^ 2 / ((b - a) * (u - a))) +
      (x - b) * ((b - T) ^ 2 / ((b - a) * (u - b))) * ((v - a) / (v - b)) +
      (u - x) * ((u - T) ^ 2 / ((u - a) * (u - b))) * ((v - a) / (v - u)) := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbu
  have h₃ := sub_pos.mpr huv
  have h₄ := sub_pos.mpr (hab.trans hbu)
  have h₅ := sub_pos.mpr (hbu.trans huv)
  field_simp
  ring

/-- The coefficient at the first node has no influence on the direction
of motion of the rescaled expression. -/
theorem partial_fraction (hab : a < b) (hbu : b < u) (huv : u < v)
    (x A B U p T : ℝ) :
    (v - a) * (four a b u v A B U (p * (v - x)) T - p) =
      (A + p * (a - x)) * ((a - T) ^ 2 / ((b - a) * (u - a))) +
      (B + p * (x - b)) * ((b - T) ^ 2 / ((b - a) * (u - b))) * ((v - a) / (v - b)) +
      (U + p * (u - x)) * ((u - T) ^ 2 / ((u - a) * (u - b))) * ((v - a) / (v - u)) := by
  have h₁ : v - a ≠ 0 := (sub_pos.mpr (hab.trans (hbu.trans huv))).ne'
  have split := last_split hab hbu huv x T
  unfold four
  rw [mul_sub, mul_add, mul_add, mul_add]
  have hw : (v - a) * (p * (v - x) * (v - T) ^ 2 / ((v - a) * (v - b) * (v - u))) =
      p * ((v - x) * (v - T) ^ 2 / ((v - b) * (v - u))) := by
    rw [mul_assoc (v - a), ← div_div, mul_div_assoc', mul_div_cancel₀ _ h₁]
    ring
  rw [hw, split, ← div_div, mul_div_cancel₀ _ h₁]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem gap_ratio {j : ℝ} (hj : a < j) (hv : j < v) (hi : v ≤ i) :
    (i - a) / (i - j) ≤ (v - a) / (v - j) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hv.trans_le hi)) (sub_pos.mpr hv)]
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_pos.mpr hj).le]

/-- Push the fourth node to the outer scale without minimizing over `T`. -/
theorem move_last {B U p : ℝ} (hab : a < b) (hbx : b < x) (hxu : x < u)
    (huv : u < v) (hvi : v ≤ i) (hB : 0 ≤ B) (hU : 0 ≤ U) (hp : 0 ≤ p)
    (A T : ℝ) :
    (i - a) * (four a b u i A B U (p * (i - x)) T - p) ≤
    (v - a) * (four a b u v A B U (p * (v - x)) T - p) := by
  have hbu := hbx.trans hxu
  rw [partial_fraction hab hbu (huv.trans_le hvi), partial_fraction hab hbu huv]
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbu
  have h₃ := sub_pos.mpr (hab.trans hbu)
  have h₄ := sub_pos.mpr hbx
  have h₅ := sub_pos.mpr hxu
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gap_ratio hab (hbu.trans huv) hvi) (by positivity)))
    (mul_le_mul_of_nonneg_left (gap_ratio (hab.trans hbu) huv hvi) (by positivity))

end
end SPR.N9.Variance

