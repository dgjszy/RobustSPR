import Mathlib.Tactic

/-!
# Paying for the initial derivative through the two value readings
-/

namespace SPR.N9.Quartet

noncomputable section


/-- The positive correction can be discarded only after the same two
readings have been compared. -/
theorem carry_value {z χ R t J U V A B a d x H W : ℝ}
    (hz : 0 < z) (hχ : 0 < χ) (ht : 0 < t) (hj : 0 < J) (hu : 0 < U)
    (hA : 0 < A) (ha : 0 ≤ a) (hd : χ * a ≤ B - A)
    (hr : R ^ 2 < z * χ) (hv : (1 + t) * U < V)
    (h₀ : z * (V * (B * (1 + J))) ≤ U * (A * R ^ 2) * (1 + x - d))
    (h₁ : A * R ^ 2 * x < A * (R ^ 2 * H + 2 * R * W) + a * R ^ 2) :
    z * (1 + t) * (1 + J) < R ^ 2 * (1 - d + H) + 2 * R * W := by
  have hb : 0 < B := by linarith only [hd,hA,mul_nonneg hχ.le ha]
  have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hv
    (mul_pos hb (add_pos zero_lt_one hj))) hz
  have h₃ : z * (1 + t) * B * (1 + J) < A * R ^ 2 * (1 + x - d) := by
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [h₀,h₂]
  have hs := mul_le_mul_of_nonneg_left hd
    (mul_pos (mul_pos hz (add_pos zero_lt_one ht)) (add_pos zero_lt_one hj)).le
  have hc : R ^ 2 < z * (1 + t) * (1 + J) * χ := by
    linarith only [hr,mul_pos (mul_pos hz hχ)
      (add_pos (add_pos ht hj) (mul_pos ht hj))]
  apply lt_of_mul_lt_mul_left _ hA.le
  linarith only [h₃,h₁,hs,mul_le_mul_of_nonneg_right hc.le ha]

end
end SPR.N9.Quartet

