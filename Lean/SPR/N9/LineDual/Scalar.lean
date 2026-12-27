import Mathlib.Tactic

/-!
# Eliminating a quadratic from a one-sided reading

The residual quadratic has value l, derivative D and leading coefficient k
at the point x. A test at x+R and the floor k R² ≤ l suffice to eliminate
all three. This requires no convexity of the shape factor.
-/
namespace SPR.N9.LineDual
noncomputable section

/-- The coefficients are scaled by the positive H² A to avoid division. -/
def level (A B σ d H c : ℝ) :=
  (1 - c) * H ^ 2 * A - (H + d) * B * (H - d + H * d * σ)

def slope (A B d H c : ℝ) :=
  H * ((H + d) * B * d - H * A * (d + c * H))

def top (A d H c : ℝ) := (d ^ 2 - c * H ^ 2) * H ^ 2 * A

variable {A B σ d H c L D k R P Q C : ℝ}

/-- The width value and slope cancel using the two equations at x. -/
theorem cancel {b e w : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hd : 0 < d) (hh : 0 < H)
    (hf : b - d * e ≤ w) (h₀ : L = H * (A * b))
    (h₁ : D = H * (A * σ * b + A * e) - A * b)
    (h₂ : c * (L + H * D + H ^ 2 * k) <
      L - d * D + d ^ 2 * k - (H + d) * (B * w)) :
    0 < level A B σ d H c * L + slope A B d H c * D + top A d H c * k := by
  have hp := mul_pos (sq_pos_of_pos hh) ha
  have ht := h₂.trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hb) (add_pos hh hd).le) _)
  rw [h₀, h₁] at ht ⊢
  unfold level slope top
  linarith only [mul_lt_mul_of_pos_left ht hp]

/-- A single evaluation of a nonnegative quadratic. -/
theorem eliminate (hr : 0 < R) (hk : 0 ≤ k) (he : k * R ^ 2 ≤ L)
    (hh : 0 ≤ L + R * D + R ^ 2 * k)
    (hi : 0 < P * L + Q * D + C * k)
    (hq : Q ≤ 0) (hp : P * R ≤ Q) (hc : P * R ^ 2 + C ≤ 2 * Q * R) : False := by
  have h₀ := mul_nonpos_of_nonpos_of_nonneg hq hh
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (sub_nonneg.mpr he)
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg hr.le hk)
  linarith only [h₀, h₁, h₂, mul_pos hr hi]

end
end SPR.N9.LineDual
