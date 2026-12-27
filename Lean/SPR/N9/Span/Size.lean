import SPR.N9.Shrink.Bound

/-!
# Eliminating the larger early distance without fixing a unit
-/

namespace SPR.N9.Span

noncomputable section


variable {A B U V X Y D m p q : ℝ}

/-- The late quadratic is below D times the larger of D and B.
If B were bigger than X, the shortened sum would force an even
larger value by the square at c. -/
theorem small_second (ha : 0 < A) (hb : 0 < B) (hab : B < A)
    (hu : 0 < U) (hv : 0 < V) (hm : 0 < m) (hd : m < D)
    (hx : D < X) (hy : X < Y) (hs : U + V < X)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p < A ^ 2 + 4 * A * B) (hq' : q < m * D + B * (D - m))
    (he : p * q * (U * V) ^ 2 = (A * B * X * Y) ^ 2) : q < X^2 := by
  have hd' := hm.trans hd
  have hx' := hd'.trans hx
  have hy' := hx'.trans hy
  have hz := mul_pos hu hv
  have hc := sub_pos.mpr hd
  rcases le_total B X with h|h
  · linarith only [hq',mul_le_mul_of_nonneg_right h hc.le,
      mul_pos (add_pos hm hx') (sub_pos.mpr hx)]
  have h₁ : q < B*X := by
    linarith only [hq',mul_pos hb (sub_pos.mpr hx),mul_pos hm (sub_pos.mpr (hx.trans_le h))]
  have h₂ : p < 5*A^2 := by linarith only [hp',mul_lt_mul_of_pos_left hab ha]
  have h₃ : 4*(U*V) < X^2 := by
    linarith only [sq_nonneg (U-V),pow_lt_pow_left₀ hs (add_pos hu hv).le (by decide : 2 ≠ 0)]
  have h₄ : 16*(U*V)^2 < (B*X)*(Y^2) := by
    have hf := pow_lt_pow_left₀ h₃ (by positivity) (by decide : 2 ≠ 0)
    have hg := mul_le_mul (mul_le_mul_of_nonneg_right h hx'.le)
      (pow_le_pow_left₀ hx'.le hy.le 2) (sq_nonneg _) (mul_pos hb hx').le
    linarith only [hf,hg]
  have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    h₂.le h₁ hq (hp.trans_lt h₂)) (sq_pos_of_pos hz)
  linarith only [he,ht,mul_lt_mul_of_pos_left h₄ (mul_pos (sq_pos_of_pos ha) (mul_pos hb hx')),
    mul_pos (mul_pos (sq_pos_of_pos ha) (mul_pos hb hx')) (sq_pos_of_pos hz)]

theorem product_tight {P N : ℝ}
    (ha : 0 < A) (hu : 0 < U) (hv : 0 < V) (hx : 0 < X) (hy : X < Y)
    (ht : P * U * V * N < A * B ^ 2 * X)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p < A ^ 2 + 4 * A * B) (hq' : q < X ^ 2)
    (he : p * q * (U * V) ^ 2 = (A * B * X * Y) ^ 2) :
    P * X * N < (1 + 4 * (B / A)) * A * U * V := by
  have h₁ := mul_pos hu hv
  have h₂ := sq_pos_of_pos (hx.trans hy)
  have h₃ := hq'.trans (pow_lt_pow_left₀ hy hx.le (by decide : 2 ≠ 0))
  have h₄ := mul_lt_mul_of_pos_right (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    hp'.le h₃ hq (hp.trans_lt hp')) (sq_pos_of_pos h₁)
  have h₅ : (A*B*X)^2 < (A ^ 2 + 4 * A * B)*(U*V)^2 := by
    apply (mul_lt_mul_iff_right₀ h₂).mp
    linarith only [h₄,he]
  rw [show (1+4*(B/A))*A = A+4*B by field_simp]
  apply (mul_lt_mul_iff_right₀ (mul_pos ha h₁)).mp
  linarith only [h₅,mul_lt_mul_of_pos_left ht (mul_pos ha hx)]

end
end SPR.N9.Span

