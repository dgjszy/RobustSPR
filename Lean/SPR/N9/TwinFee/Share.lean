import SPR.N9.TwinFee.Mix

/-!
# The non-leading Newton share cannot exceed the price of the low roots
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {h L V I P A β Θ z i : ℝ}

def unitPrice (h L V : ℝ) := h * L * V / ((1 + L) * V + h * L)

/-- The same β occurs on both axes. The sign of the Θ term matters. -/
theorem share (hh : 0 < h) (hl : 0 < L) (ht : h ≤ L) (hv : L ≤ V)
    (hi : 0 ≤ I) (hp : 1 ≤ P) (hw : 0 ≤ Θ) (hz : 0 ≤ z)
    (he : V * P = V + β + Θ / (V + I))
    (ha : A = h * L - β * (1 + L) + Θ)
    (hc : (1 - z) * (h * L * P) = A) :
    z * unitPrice h L V ≤ β := by
  have vp := hl.trans_le hv
  have hd : h * L ≤ V * (V + I) := by
    have hb : h ≤ V := ht.trans hv
    exact mul_le_mul hb (by linarith) hl.le vp.le
  have hx := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ Θ / (V + I))
  have heq : Θ * V = V * (V + I) * (Θ / (V + I)) := by field_simp
  rw [unitPrice,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he₁ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ z * h * L * V by positivity)
  linarith only [he₁,hx,heq,congrArg (· * V) hc,congrArg (· * V) ha,
    congrArg (· * (h * L)) he]

end
end SPR.N9.TwinFee
