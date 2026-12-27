import Mathlib.Tactic

/-!
# Two elementary rational bounds before taking the earlier jet

The normalized argument r is the fraction (v-u)/v. All distances
here are reciprocals measured in units of v.
-/
namespace SPR.N9.BodyTangent
noncomputable section

def first (C Z r : ℝ) := (1 - C * r) / (1 - Z * r) ^ 2
def last (D J X r : ℝ) := (1 + D * r) * (1 + J * r) / (1 + X * r) ^ 2

variable {C Z r A B X D J : ℝ}

/-- Keep a second-order term supplied by the true early pole. -/
theorem early (hr : 0 < r) (hz : 1 ≤ Z) (ht : Z * r < 1)
    (ha : 0 ≤ A) (he : A = C - 2 * Z) :
    first C Z r ≤ 1 - A * r - A * r ^ 2 := by
  have hp : 0 < Z := by linarith only [hz]
  have h := sub_pos.mpr ht
  have hw : 0 ≤ A * (Z - 1) * (1 - Z * r) ^ 2 := by positivity
  have id : (1 - A * r - A * Z * r ^ 2) * (1 - Z * r) ^ 2 - (1 - C * r) =
      r ^ 2 * (Z ^ 2 + A * Z * (1 + (Z * r) * (1 - Z * r))) := by
    rw [he]
    ring
  have hn : 0 ≤ Z ^ 2 + A * Z * (1 + Z * r * (1 - Z * r)) := by positivity
  rw [first,div_le_iff₀ (sq_pos_of_pos h)]
  linarith only [id,mul_nonneg (sq_nonneg r) hn,mul_nonneg (sq_nonneg r) hw]

/-- The two remaining late factors pull in opposite directions. -/
theorem late (hr : 0 < r) (hx : 0 < X) (hd : X < D) (hj : J < X)
    (hb : 0 ≤ B) (he : B = D + J - 2 * X) :
    last D J X r ≤ 1 + B * r := by
  have hp : 0 < 1 + X * r := by positivity
  rw [last,div_le_iff₀ (sq_pos_of_pos hp)]
  have eq : (1 + B * r) * (1 + X * r) ^ 2 - (1 + D * r) * (1 + J * r) =
      r ^ 2 * ((D - X) * (X - J) + B * X * (1 + X * r)) := by
    rw [he]
    ring
  have h₁ := sub_pos.mpr hd
  have h₂ := sub_pos.mpr hj
  exact sub_nonneg.mp (eq.symm ▸ (show 0 ≤ r ^ 2 *
    ((D - X) * (X - J) + B * X * (1 + X * r)) by positivity))

end
end SPR.N9.BodyTangent
