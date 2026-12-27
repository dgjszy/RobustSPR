import SPR.N9.EarlyFour.Signs

/-!
# Two residues from moving both comparison rates to v

The first is the extrapolated price already used at the first lower
contact. The second is strictly positive for a pole beyond c.
-/
namespace SPR.N9.EarlyFour
noncomputable section

def offer (z a b v A B : ℝ) := A + RentDrop.scale z a b v * (A - B)

def reserve (a b c e z v A B : ℝ) :=
  v * (v - c) * (v - e) * (A - B) / ((v - z) * (v - a) * (v - b) * (b - a))

private theorem separate {z a b v : ℝ} (e : ℝ) (ha : a < b) (hz : z < v) (hv : b < v) :
    (e - a) * a * (b - z) / (v - a) + (b - e) * b * (a - z) / (v - b) =
      (b - a) * (z * (e - z) / (v - z) +
        (a - z) * (b - z) * v * (v - e) / ((v - z) * (v - a) * (v - b))) := by
  have h₁ := sub_pos.mpr hv
  have h₂ := sub_pos.mpr (ha.trans hv)
  have h₃ := sub_pos.mpr hz
  field_simp
  ring

private theorem return_price {z a b v : ℝ} (c e A B : ℝ)
    (ha : a < b) (hz : z < v) :
    rebate a b c e z A B + (a - z) * (b - z) * (v - c) * (A - B) * (z * (e - z) / (v - z)) =
      (b - a) * cover c e z * offer z a b v A B := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hz
  unfold rebate cover offer RentDrop.scale
  field_simp
  ring

set_option maxHeartbeats 800000 in
-- Clearing the three denominators leaves the two symbolic residue products.
theorem residues {z a b v : ℝ} (c e A B : ℝ)
    (ha : a < b) (hz : z < v) (hv : b < v) :
    base a b c e z v A B =
      (b - a)^3 * (cover c e z * offer z a b v A B +
        (a - z)^2 * (b - z)^2 * reserve a b c e z v A B) := by
  let f := (a - z) * (b - z) * (v - c) * (A - B)
  have h₁ : base a b c e z v A B = f * (b - a) *
      ((e - a) * a * (b - z) / (v - a) + (b - e) * b * (a - z) / (v - b)) +
    (b - a)^2 * rebate a b c e z A B := by
    unfold base f
    rw [mul_add]
    simp only [div_eq_mul_inv, sq, mul_left_comm, mul_comm, mul_assoc]
  have h₂ : (b - a)^2 * (f * ((a - z) * (b - z) * v * (v - e) / ((v - z) * (v - a) * (v - b)))) =
      (b - a)^3 * ((a - z)^2 * (b - z)^2 * reserve a b c e z v A B) := by
    have h₃ := sub_pos.mpr ha
    unfold reserve f
    field_simp
  have hx : rebate a b c e z A B + f * (z * (e - z) / (v - z)) =
      (b - a) * cover c e z * offer z a b v A B := return_price c e A B ha hz
  rw [h₁,separate e ha hz hv, mul_add ((b - a)^3),← h₂]
  linear_combination (b - a)^2 * hx

end
end SPR.N9.EarlyFour
