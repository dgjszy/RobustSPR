import SPR.N9.Roof.Price

/-!
# Weights at one positive point in the divided coordinates
-/

namespace SPR.N9.Roof

noncomputable section

/-- Normalize each term before comparison to keep the denominators separate. -/
theorem account {y k s h w f θ ξ A B a η J : ℝ} (hj : 0 < J)
    (hy : 0 < y) (hk : 0 < k) (hs : 0 < s) (hh : 0 < h)
    (hw : 0 < w) (hf : 0 < f) (ha : 0 < A) (hb : 0 < B)
    (hd : ξ ≤ 1) (hx : 1 - (A + B) ≤ ξ)
    (hwf : w ≤ f)
    (hr : (f + h + k * (1 + θ) + s / 2) / ((y + f) ^ 2 * (y + h)) ≤
      (2 + k / (k + w) * (1 + θ)) / (y + w) ^ 2)
    (hc : (y + s * A) ^ 2 * (y + s * B) ^ 2 * (y + f) ^ 2 * (y + h) ^ 2 ≤
      ((y - a * k) * (y - η * k)) ^ 2 * (y + s) ^ 2 * (y + h) ^ 2 * ((y + s) / y) +
        2 * (f + h + k * (1 + θ) + s / 2) * y * (y + h) * (y + (s + J) / 2) * (y + s) ^ 4) :
    (y / (y + s) * (1 - ξ * (s / (y + s)))) ^ 2 ≤
      (y / (y + w) * (1 - a * (k / y)) * (1 - η * (k / y))) ^ 2 * (y/(y+s)) +
        2 * (y / (y + w)) * ((y + (s + J) / 2) / (y + w)) * (2 + k / (k + w) * (1 + θ)) := by
  let v := (y+f)^2*(y+h)^2*(y+s)^4
  have hv : 0 < v := by unfold v; positivity
  have he₁ : y*(y+s-ξ*s) ≤ (y+s*A)*(y+s*B) := by
    linarith only [mul_le_mul_of_nonneg_right hx (mul_pos hy hs).le,
      mul_pos (sq_pos_of_pos hs) (mul_pos ha hb)]
  have he₂ := pow_le_pow_left₀ (mul_nonneg hy.le (show 0 ≤ y+s-ξ*s by
    linarith only [hy,mul_le_of_le_one_left hs.le hd])) he₁ 2
  have hb₁ :
      (y/(y+s)*(1-ξ*(s/(y+s))))^2 ≤
        (y+s*A)^2*(y+s*B)^2*(y+f)^2*(y+h)^2/v := by
    unfold v
    field_simp
    linarith only [he₂]
  refine hb₁.trans ((div_le_div_of_nonneg_right hc hv.le).trans ?_)
  rw [add_div]
  apply add_le_add
  · calc
      _ = ((y-a*k)*(y-η*k))^2/((y+f)^2*y*(y+s)) := by unfold v; field_simp
      _ ≤ ((y-a*k)*(y-η*k))^2/((y+w)^2*y*(y+s)) := by
        gcongr
      _ = _ := by field_simp
  · have hi := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*y*(y+(s + J) / 2) by positivity)
    convert hi using 1
    · unfold v
      field_simp
    · field_simp

end
end SPR.N9.Roof

