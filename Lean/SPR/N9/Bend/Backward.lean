import SPR.N9.Bend.Even

/-!
# Bounding the excess of an even monomial above the affine part
-/

namespace SPR.N9.Bend

noncomputable section



namespace Shape

variable (P : Shape)


theorem price_zero : P.price 0 = 0 := by
  rw [price,max_eq_left (by push_cast; linarith only [P.gp,P.np]),mul_zero]

theorem price_succ (k : ℕ) :
    P.price (k + 1) = (P.p + 1) * max 0 ((k : ℝ) * P.n - P.g) := by
  rw [price,Nat.cast_succ,add_sub_cancel_right]

theorem back_E (i : ℕ) (hi : i ≤ 4) : P.E i P.y ≤
    P.W P.y * (1 + (P.e₁ i - P.w₁) * P.y + P.price i * P.y ^ 2) := by
  have h := mul_le_mul_of_nonneg_left P.back_root (sub_pos.mpr P.py).le
  rw [← mul_assoc] at h
  rw [E]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg (sub_pos.mpr P.ny1).le i)).trans ?_
  cases i with
  | zero =>
    have hh : (1 - P.p * P.y) * (1 + P.g * P.y) ≤
        (1 - P.n * P.y) * (1 + (P.g - P.p + P.n) * P.y) := by
      linarith only [mul_pos (mul_pos (sub_pos.mpr P.pn) (add_pos P.gp P.np))
        (pow_pos P.yp 2)]
    rw [P.price_zero,pow_zero,zero_mul,add_zero,mul_one,
      show P.e₁ 0 - P.w₁ = P.g - P.p + P.n by unfold e₁ w₁ g δ; push_cast; ring,W]
    convert mul_le_mul_of_nonneg_left hh P.Yp.le using 1 <;> ac_rfl
  | succ k =>
    have hh := even_back P.np P.nh P.yp P.ny1 P.gp P.pp P.py k (by omega)
    rw [P.price_succ,show P.e₁ (k + 1) - P.w₁ = P.g - P.p - (k : ℝ) * P.n by
        unfold e₁ w₁ g δ; push_cast; ring,pow_succ]
    convert mul_le_mul_of_nonneg_left hh P.Wp.le using 1
    unfold W
    ac_rfl

end Shape

end
end SPR.N9.Bend

