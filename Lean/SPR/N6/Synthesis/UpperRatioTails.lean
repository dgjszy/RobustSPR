import SPR.N6.Construction.UpperRatioTails
import SPR.N6.Synthesis.FixedEven

/-! Direct use of both original upper-ratio cores in the sextic strict lift. -/
namespace SPR.N6

/-- The two frequency signs supply the same numerator throughout a varying-even
box. The fixed-even construction covers the remaining boxes. -/
theorem synthesis_from_upper_ratio_tails : RobustSPRStatement := by
  intro B hB
  by_cases hw : B.EvenVarying
  · obtain ⟨q⟩ := B.even_geometry hB hw
    let p := q.outerParameters
    have hA : 0 < p.A := q.a_pos.trans q.a_lt_A
    have he : 0 < p.e := sub_pos.mpr q.A_lt_B
    have hf : 0 < p.f := sub_pos.mpr q.B_lt_b
    have hg : 0 < p.g := sub_pos.mpr q.b_lt_c
    obtain ⟨h₁,h₂,h₃⟩ := q.outer_widths
    have hB' : p.B = q.B := by simp [p, EvenGeometry.outerParameters, OuterParameters.B]
    have hb' : p.b = q.b := by
      simp [p, EvenGeometry.outerParameters, OuterParameters.b, OuterParameters.B]
    have hc' : p.c = q.c := by
      simp [p, EvenGeometry.outerParameters, OuterParameters.c, OuterParameters.b, OuterParameters.B]
    have hm : (p.e+p.f+p.g)/p.f = (q.c-q.A)/(q.b-q.B) := by
      dsimp [p, EvenGeometry.outerParameters]
      ring
    apply q.synthesis_of_upper_ratio_cores hB
    · intro t ht
      have hs := p.upper_ratio_sign false t hA he hf hg h₁ h₂ h₃ (hb' ▸ ht)
      simpa only [hm,hB',hb',hc'] using! hs
    · intro t ht₀ htB
      have hs := p.upper_ratio_sign true t hA he hf hg h₁ h₂ h₃ ⟨ht₀,hB' ▸ htB⟩
      simpa only [hm,hB',hb',hc'] using! hs
  · have h₂ := le_antisymm B.h2 (le_of_not_gt (fun h => hw (Or.inl h)))
    have h₄ := le_antisymm B.h4 (le_of_not_gt (fun h => hw (Or.inr (Or.inl h))))
    have h₆ := le_antisymm B.h6 (le_of_not_gt (fun h => hw (Or.inr (Or.inr h))))
    exact B.fixed_even_synthesis hB h₂ h₄ h₆

end SPR.N6
