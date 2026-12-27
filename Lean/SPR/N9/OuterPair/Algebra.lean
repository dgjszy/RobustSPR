import SPR.N9.TwoPoles.Physical

/-!
# A distance product from a secant or its diagonal

We retain both distances from the third weak root. In the secant identity
the factor D - A is canceled only on the strictly ordered branch.
-/

namespace SPR.N9.OuterPair
noncomputable section

variable {H Y A D : ℝ}

/-- The reciprocal price in coordinates relative to the weak root. -/
def price (H Y t : ℝ) := (t + H) ^ 2 * (t + Y) / t

theorem secant (ha : 0 < A) (hd : A < D) (hh : 0 < H) (hy : 0 < Y)
    (hs : price H Y D < price H Y A) :
    A * (2 * D + Y) < H * Y := by
  have he :
      D * ((A + H) ^ 2 * (A + Y)) - A * ((D + H) ^ 2 * (D + Y)) =
        (D - A) * ((H + A) * (H * Y - A * (2 * D + Y)) - A * (D - A) * (D + Y)) := by ring
  rw [price, price, div_lt_div_iff₀ (ha.trans hd) ha] at hs
  have hz : 0 < D * ((A + H) ^ 2 * (A + Y)) - A * ((D + H) ^ 2 * (D + Y)) := by
    rw [sub_pos, mul_comm D, mul_comm A]
    exact hs
  rw [he] at hz
  have h := sub_pos.mp (pos_of_mul_pos_right hz (sub_pos.mpr hd).le)
  exact sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos (mul_pos ha (sub_pos.mpr hd)) (add_pos (ha.trans hd) hy)).trans h)
    (add_pos hh ha).le)

theorem diagonal (ha : 0 < A) (hh : 0 < H) (hy : 0 < Y)
    (hs : 2 / (A + H) + 1 / (A + Y) < 1 / A) :
    A * (2 * A + Y) < H * Y := by
  have hh' := add_pos ha hh
  have hy' := add_pos ha hy
  field_simp at hs
  linarith only [hs]

end
end SPR.N9.OuterPair
