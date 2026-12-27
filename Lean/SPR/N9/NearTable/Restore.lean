import SPR.N9.NearTable.Ratio

/-!
# Restoring the actual distance to the last contact in the two-pole obstruction
-/

noncomputable section
namespace SPR.N9.NearTable

variable {C u m w z n E δ h Z d q : ℝ}

theorem restore (hz : z = C * u) (hq : C = (q - 1) * w) (hn : n = z + 1)
    (hp : 0 < q - 1) (hh : 0 < h) (he : 0 < E)
    (ha : d * (C * E * E * h) ≤ u * residual C u m w E δ h Z) :
    d * E * C * (q - 1) + Z * m * (q - n) * z * δ / (h * E) ≤ z * (C + m) * (q - 1 + m) := by
  have ht := mul_le_mul_of_nonneg_right ha hp.le
  rw [← le_sub_iff_add_le',div_le_iff₀ (mul_pos hh he)]
  unfold residual at ht
  rw [hn,hz,hq]
  rw [hq] at ht
  linarith only [ht]

end SPR.N9.NearTable
end
