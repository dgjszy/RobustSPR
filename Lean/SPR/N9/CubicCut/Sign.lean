import SPR.N9.CubicCut.Shape

/-!
# Negativity to the right of a strictly positive endpoint
-/
namespace SPR.N9.CubicCut
noncomputable section

open SPR.N8

theorem check {h j b : ℝ} (hb : 0 < curve h j b) :
    (∃ y, b < y ∧ curve h j y < 0) ↔ signs b h j := by
  constructor
  · rintro ⟨y,ht,hy⟩
    obtain ⟨h₁,h₂⟩ := fall hb hy ht
    have hh : 0 < h := by linarith only [h₁,sq_nonneg b]
    have hs := Real.sq_sqrt hh.le
    have hr := Real.sqrt_pos.mpr hh
    have hx : b < 2*Real.sqrt h := by
      apply lt_of_not_ge
      intro hn
      linarith only [h₁,hs,pow_le_pow_left₀ (by positivity) hn 2]
    have hz : -2*Real.sqrt h < y := by
      by_contra! hn
      have he : 2*Real.sqrt h ≤ -y := by linarith only [hn]
      linarith only [h₂,hs,pow_le_pow_left₀ (by positivity) he 2]
    have hu := cap hb hx hh
    have hv := low hy hz hh
    refine ⟨hh,?_,?_⟩
    · rcases lt_or_ge b 0 with hn|hn
      · exact Or.inl hn
      right
      by_contra! hc
      have he := mul_nonneg (sub_pos.mpr ht).le
        (show 0 ≤ y^2+y*b+b^2-3*h by
          linarith only [hc,pow_le_pow_left₀ hn ht.le 2,mul_le_mul_of_nonneg_right ht.le hn])
      unfold curve at hb hy
      linarith only [he,hb,hy]
    · linarith only [mul_pos hu (neg_pos.mpr hv),congrArg (fun z => h^2*z) hs]
  rintro ⟨hh,he,hd⟩
  have hs := Real.sq_sqrt hh.le
  have hr := Real.sqrt_pos.mpr hh
  refine ⟨Real.sqrt h,?_,?_⟩
  · rcases he with hn|hn
    · exact hn.trans hr
    by_contra! hx
    linarith only [hn,hs,pow_le_pow_left₀ hr.le hx 2]
  have hv : j < 2*h*Real.sqrt h := by
    by_contra! hx
    linarith only [hd,pow_le_pow_left₀ (by positivity) hx 2,congrArg (fun z => h^2*z) hs]
  unfold curve
  linarith only [hv,congrArg (fun z => Real.sqrt h*z) hs]

end
end SPR.N9.CubicCut
