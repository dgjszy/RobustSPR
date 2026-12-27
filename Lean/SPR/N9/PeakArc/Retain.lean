import SPR.N9.PeakArc.Price

/-!
# Retaining the distance to the fifth point in the budget

Cancellation of the pole residue changes W to W times (f-s)/(f-c).
This improves the unit cap even when the price at the fifth row
is larger than the extrapolated price.
-/

noncomputable section
namespace SPR.N9.PeakArc
open PeakChart

variable {r c s e v f z : ℝ}

theorem residual (hr : r < c) (hc : c < z) (he : e < z) (hf : z < f)
    {q : ℝ} (hp : q * rate r c s z f < low r c s e z) :
    q * (1 - (c - r) / (z - r) * ((f - s) / (f - c))) < (z - s) / (z - e) := by
  have hv := sub_pos.mpr hc
  have hu := sub_pos.mpr (hr.trans hc)
  have hx := sub_pos.mpr (hc.trans hf)
  have hy := sub_pos.mpr he
  have H : rate r c s z f * ((z - c) / (z - r)) =
      1 - (c - r) / (z - r) * ((f - s) / (f - c)) := by
    rw [rate]
    field_simp
    ring
  have hh : low r c s e z * ((z - c) / (z - r)) = (z - s) / (z - e) := by
    rw [low]
    field_simp
  rw [← H, ← mul_assoc, ← hh]
  exact mul_lt_mul_of_pos_right hp (div_pos hv hu)

/-- Only a chord test is required of the three prices. -/
theorem retain (hr : r < c) (hs : c < s) (hv : s < v) (he : e < v)
    (hz : v < z) (hf : z < f) {A B C : ℝ} (ha : 0 < A) (hc : 0 < C)
    (hh : (f - e) * B - (v - e) * C ≤ (f - v) * A)
    (hp : low r c s e f * C < low r c s e v * B) :
    min 1 (C / A) * (1 - (c - r) / (z - r) * ((f - s) / (f - c))) <
      (z - s) / (z - e) := by
  have hq := (le_div_iff₀ ha).mp (min_le_right 1 (C / A))
  exact residual hr ((hs.trans hv).trans hz) (he.trans hz) hf
    (transfer hr hs hv he hz hf (le_min zero_le_one (div_pos hc ha).le)
      (min_le_left _ _) (charge hr hs hv he (hz.trans hf) ha hq hh hp))

end SPR.N9.PeakArc
end
