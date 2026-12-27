import SPR.N9.Radial.Lane

/-!
# Reduction to both tips at fixed area
-/
namespace SPR.N9.Radial
noncomputable section

/-- The fee after the last root has been traded for the product F. -/
def charge (t b K J F x : ℝ) :=
  1 + (x-t)*J + (F/x-b)*((b-x)*K + (x-t)*J)/(b-t)

private theorem fall {x y b F : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ b) (hF : b^2 ≤ F) : y+F/y ≤ x+F/x := by
  have hp := hx.trans_le hxy
  have ht : x*y ≤ F := (mul_le_mul (hxy.trans hy) hy hp.le (hp.le.trans hy)).trans
    (by rw [← sq]; exact hF)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ht)]

theorem tips {t b K J F a x : ℝ} (ht : t < b) (ha : 0 < a) (hl : a ≤ x)
    (hu : x ≤ b) (hF : b^2 ≤ F) :
    charge t b K J F a ≤ charge t b K J F x ∨
    charge t b K J F b ≤ charge t b K J F x := by
  have hm := ha.trans_le hl
  have hp := hm.trans_le hu
  have he (r : ℝ) (hr : 0 < r) :
      (charge t b K J F x - charge t b K J F r)*(b-t) =
      (x+F/x-(r+F/r))*(b*K-t*J) := by
    have h := sub_pos.mpr ht
    unfold charge
    field_simp
    ring
  rcases le_total (b*K-t*J) 0 with hc|hc
  · left
    have h := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (fall ha hl hu hF)) hc
    rw [← he a ha] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (sub_pos.mpr ht))
  right
  have h := mul_nonneg (sub_nonneg.mpr (fall hm hu le_rfl hF)) hc
  rw [← he b hp] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (sub_pos.mpr ht))

end
end SPR.N9.Radial
