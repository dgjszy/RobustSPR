import SPR.N9.Ratio115.Physical

/-!
# Removing the last-root positions from the two-pole estimate
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem near_lower {L : Twin.Pair} (h : C.Joint L) :
    2*((C.nearest-C.h)/(C.nearest-C.τ)) <
      (C.h-C.β)/(C.nearest-C.β) := by
  have ht := C.nearest_ok
  have hh := sub_pos.mpr ht.1
  have hu := div_pos hh (sub_pos.mpr (ht.2.trans (C.δp.trans C.pl)))
  have hv := div_pos hh (sub_pos.mpr (ht.2.trans C.δn))
  have hr := div_lt_div_of_pos_left hh (sub_pos.mpr (C.ry.trans (C.yh.trans ht.1)))
    (sub_lt_sub_left C.τr C.nearest)
  have hb := C.βk.trans C.ky
  have hz := sub_pos.mpr (C.yh.trans ht.1)
  have he : (C.h-C.y)/(C.nearest-C.y) < (C.h-C.β)/(C.nearest-C.β) := by
    rw [div_lt_div_iff₀ hz (sub_pos.mpr (hb.trans (C.yh.trans ht.1)))]
    linarith only [mul_pos (sub_pos.mpr hb) hh]
  have hs := h.gap
  unfold distance at hs
  linarith only [hs,hr,hu,hv,he]

/-- Shift the two positive distances to any lower bound for the nearer outer root.
If this crosses h the same strict estimate still follows. -/
theorem move_left {L : Twin.Pair} (h : C.Joint L)
    {b : ℝ} (hb : 0 < b) (ht : C.β+b < C.nearest) :
    2*b^2 < (C.h-C.β)*(C.β-C.τ+3*b) := by
  have hh := C.nearest_ok.1
  have hβ := C.βh
  have htβ := C.τr.trans (C.ry.trans C.yh)
  have hy := C.near_lower h
  rw [← mul_div_assoc,div_lt_div_iff₀ (sub_pos.mpr (htβ.trans hh))
    (sub_pos.mpr (hβ.trans hh))] at hy
  by_cases ho : C.β+b ≤ C.h
  · have hj := C.τr.trans (C.rc.trans (C.cd.trans (C.dx.trans C.xβ)))
    linarith only [mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hj),
      mul_nonneg (sub_nonneg.mpr ho) hb.le,sq_pos_of_pos hb]
  have hc : 0 < 2*(C.nearest-C.β+b)-3*(C.h-C.β) := by
    linarith only [lt_of_not_ge ho,hh,hb]
  linarith only [hy,mul_pos (sub_pos.mpr ht) hc]

end
end SPR.N9.Pole44.Chart
