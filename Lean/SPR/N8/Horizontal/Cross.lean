import SPR.N8.Horizontal.Frame

/-!
# Scalar arithmetic for the interior reading

The two external factors occur twice in the denominator.
One can therefore spend one copy of f+h before estimating the remainder.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


theorem overcost {y f h w k b : ℝ} (hy : 0 < y) (hf : w ≤ f)
    (hw : 0 < w) (hk : 0 < k) (hb : 0 ≤ b) (h₁ : w ^ 2 ≤ f * h)
    (h₂ : 2 * w ≤ f + h) (hs : h ≤ f) (h0 : k ≤ y) :
    (f + h + k * b) / ((y + f) ^ 2 * (y + h)) ≤ (2 + k / (k + w) * b) / (y + w) ^ 2 := by
  have hp := hw.trans_le hf
  have hg : (y+w)^2 ≤ (y+f)*(y+h) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hy.le]
  have hx : (f+h+k*b)/(y+f) ≤ 2+k/(k+w)*b := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ k+w by positivity),
      mul_nonneg (mul_nonneg hk.le hb)
        (add_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hf)),
      mul_pos hy (show 0 < k+w by positivity)]
  rw [sq, mul_assoc,← div_div]
  exact div_le_div₀ (by positivity) hx (by positivity) hg

theorem product_less {u v k y a e : ℝ} (hk : 0 < k) (hy : k ≤ y)
    (hv : v < 1) (hu : u < v)
    (hs : a + e ≤ u + v) (he : a * e = u * v) :
    (y - u * k) ^ 2 * (y - v * k) ^ 2 ≤ ((y - a * k) * (y - e * k)) ^ 2 := by
  have hi := hk.trans_le hy
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg
    (sub_nonneg.mpr ((mul_lt_of_lt_one_left hk (hu.trans hv)).le.trans hy))
    (sub_nonneg.mpr ((mul_lt_of_lt_one_left hk hv).le.trans hy)))
  linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hk hi).le,
    congrArg (fun x => x*k^2) he]


/-- Normalize each term before comparison to keep the denominators separate. -/
theorem weight {y k s h w f θ ξ A B a η : ℝ}
    (hy : 0 < y) (hk : 0 < k) (hs : 0 < s) (hh : 0 < h)
    (hw : 0 < w) (hf : 0 < f) (ha : 0 < A) (hb : 0 < B)
    (hd : ξ ≤ 1) (hx : 1 - (A + B) ≤ ξ)
    (hwf : w ≤ f)
    (hr : (f + h + k * (1 + θ)) / ((y + f) ^ 2 * (y + h)) ≤ (2 + k / (k + w) * (1 + θ)) / (y +
      w) ^ 2)
    (hc : (y + s * A) ^ 2 * (y + s * B) ^ 2 * (y + f) ^ 2 * (y + h) ^ 2 ≤
      ((y - a * k) * (y - η * k)) ^ 2 * (y + s) ^ 2 * (y + h) ^ 2 +
        2 * (f + h + k * (1 + θ)) * y * (y + h) * (y + s) ^ 5) :
    (y / (y + s) * (1 - ξ * (s / (y + s)))) ^ 2 ≤
      (y / (y + w) * (y / (y + s)) * (1 - a * (k / y)) * (1 - η * (k / y))) ^ 2 +
        2 * (y / (y + w)) * ((y + s) / (y + w)) * (2 + k / (k + w) * (1 + θ)) := by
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
      _ = ((y-a*k)*(y-η*k))^2/((y+f)^2*(y+s)^2) := by unfold v; field_simp
      _ ≤ ((y-a*k)*(y-η*k))^2/((y+w)^2*(y+s)^2) := by
        gcongr
      _ = _ := by field_simp
  · have hi := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*y*(y+s) by positivity)
    convert hi using 1
    · unfold v
      field_simp
    · field_simp

end
end SPR.N8.Horizontal
