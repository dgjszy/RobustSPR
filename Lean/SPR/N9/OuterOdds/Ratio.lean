import SPR.N9.OuterOdds.Late

/-!
# A quadratic inequality for the ratio of two late distances
-/
noncomputable section
namespace SPR.N9.OuterOdds
variable (C : Pole44.Chart)

theorem late_strict {t : ℝ} (ht : C.h < t) : gap C C.h < gap C t := by
  have ht' := C.τh.trans ht
  rw [gap, gap, div_lt_div_iff₀ (sub_pos.mpr C.τh) (sub_pos.mpr ht')]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr (C.τc.trans (C.cd.trans C.dx)))]

/-- The true penultimate pole bound in relative coordinates. -/
theorem half_gap :
    gap C C.δ / (2 - gap C C.δ) < gap C C.j := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  have hp := (Single.bounds C hn).2
  have hxy := C.xβ.trans (C.βk.trans C.ky)
  have hj := sub_pos.mpr (C.τh.trans C.hj)
  have hx := sub_pos.mpr (C.τc.trans (C.cd.trans C.dx))
  have hd := sub_pos.mpr (C.τh.trans (C.hj.trans C.jδ))
  have hm : 0 < 2 - gap C C.δ := by linarith only [gap_lt C (C.xh.trans (C.hj.trans C.jδ))]
  rw [div_lt_iff₀ hm]
  unfold gap
  field_simp
  have he : C.δ + C.x < 2 * C.j := by linarith only [C.δp,hp,hxy]
  linarith only [mul_pos hx (sub_pos.mpr he)]

theorem scaled_pair :
    C.headPrice C.h * (gap C C.j - gap C C.h) * (gap C C.ν - gap C C.h) <
      (1 - gap C C.j) * (1 - gap C C.ν) * gap C C.h ^ 2 := by
  have hs := post_pair C
  rw [← gap_diff C C.hj, ← gap_diff C C.hν] at hs
  have hh := gap_pos C C.xh
  have hj := sub_pos.mpr (gap_lt C (C.xh.trans C.hj))
  have hn := sub_pos.mpr (gap_lt C (C.xh.trans C.hν))
  generalize gap C C.h = h at *
  generalize gap C C.ν = u at *
  generalize gap C C.j = j at *
  field_simp at hs
  linarith only [hs]

/-- Exact comparison used to test any candidate lower bound for H/M. -/
theorem ratio_quadratic :
    C.headPrice C.h / ((1 - gap C C.j) * (1 - gap C C.ν)) *
        (gap C C.j / gap C C.ν - gap C C.h / gap C C.ν) *
        (1 - gap C C.h / gap C C.ν) <
      (gap C C.h / gap C C.ν) ^ 2 := by
  have hs := scaled_pair C
  have hm := gap_pos C (C.xh.trans C.hν)
  have hj := sub_pos.mpr (gap_lt C (C.xh.trans C.hj))
  have hn := sub_pos.mpr (gap_lt C (C.xh.trans C.hν))
  generalize gap C C.h = h at *
  generalize gap C C.ν = u at *
  generalize gap C C.j = j at *
  field_simp
  linarith only [hs]

end SPR.N9.OuterOdds
end
