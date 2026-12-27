import SPR.N9.NearTable.Actual

/-!
# The one-pole obstruction as a concave quadratic in the even leading value
-/

noncomputable section
namespace SPR.N9.NearTable

/-- Slope reading, with the intercept V=Ωz / n and cost I=hE / (nz). -/
def onePole (C z n m f h O : ℝ) :=
  let V := O * z / n
  let X := (O - 1) * f / z
  let I := h * (z + m) / (n * z)
  I * (X * z * (C + m) - V * (C - z)) - V * V - V * X * m

variable {C z n m f h B' H' G' F' O b : ℝ}

theorem clear_slope (hz : 0 < z) (hn : 0 < n) (hb : 0 < b)
    (hp : 0 < B') (hg : 0 < G') (hf : F' = B' * f) (hh : n * H' = G' * h)
    (hc : 0 ≤ slopeForm C m z n (z + m) (C - z) F' B' H' G' O b) :
    0 ≤ onePole C z n m f h (O / b) := by
  have he : slopeForm C m z n (z + m) (C - z) F' B' H' G' O b =
      (b * b * z * n * n * G' * B') * onePole C z n m f h (O / b) := by
    rw [hf,show H' = G' * h / n from (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans hh)]
    unfold slopeForm onePole
    dsimp only
    field_simp
  rw [he] at hc
  exact nonneg_of_mul_nonneg_right hc (by positivity)

theorem interpolate {l u : ℝ} (hz : 0 < z) (hn : 0 < n) (hm : 0 < m)
    (hf : 0 < f) (hl : l < O) (hu : O < u)
    (h₁ : 0 ≤ onePole C z n m f h l) (h₂ : 0 ≤ onePole C z n m f h u) :
    0 ≤ onePole C z n m f h O := by
  have h₃ : 0 < (u - O) * (O - l) * (u - l) * (z * z / (n * n) + f * m / n) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl))
      (sub_pos.mpr (hl.trans hu))) (by positivity)
  have he : (u - l) * onePole C z n m f h O =
      (u - O) * onePole C z n m f h l + (O - l) * onePole C z n m f h u+
        (u - O) * (O - l) * (u - l) * (z * z / (n * n) + f * m / n) := by
    unfold onePole
    dsimp only
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hl.trans hu))
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) h₁)
    (mul_nonneg (sub_nonneg.mpr hl.le) h₂)) h₃.le

end SPR.N9.NearTable
end
