import SPR.N9.OuterOdds.Endpoint

/-!
# One midpoint estimate for the outer gap

There is no split according to the position of η. The same point
between v and x works on the entire ordered region.
-/
noncomputable section
namespace SPR.N9.OuterOdds

theorem outer_factor {a v x b δ : ℝ} (ha : a < v) (hv : v < x)
    (hb : x < b) (hd : b < δ) (h : 5*(δ-x) ≤ x-v) :
    (δ-a)*(δ-b) < ((x+v)/2-a)*(b-(x+v)/2) := by
  have h₁ : δ-a < 5/2*((x+v)/2-a) := by linarith only [ha,hv,h]
  have h₂ : δ-b ≤ 2/5*(b-(x+v)/2) := by linarith only [hb,h]
  have hp : 0 < 5/2*((x+v)/2-a) := by linarith only [ha,hv]
  have hh := mul_lt_mul h₁ h₂ (sub_pos.mpr hd) hp.le
  linarith only [hh]

/-- Both charts. The strict width comparison also holds for a constant width. -/
theorem five_gap (C : Pole44.Chart) :
    C.x-C.v < 5*(C.δ-C.x) := by
  by_contra! h
  have hp := C.τp.trans (C.τw.trans (C.wu.trans C.uv))
  have hv := C.vd.trans C.dx
  have he := C.ηb.trans (C.bc.trans (C.cw.trans (C.wu.trans C.uv)))
  have hk := C.xβ.trans (C.βh.trans C.hν)
  have hd := C.νN.trans C.Nδ
  have hb := C.βh.trans (C.hν.trans hd)
  have h₁ := outer_factor hp hv C.xβ hb h
  have h₂ := outer_factor he hv hk hd h
  rw [sub_zero,sub_zero] at h₁
  have hh := middle C (t := (C.x+C.v)/2)
    (by linarith only [C.uv,hv]) (by linarith only [hv,hk,C.νN])
  have h₃ := mul_pos (hp.trans (hv.trans (C.xβ.trans hb))) (sub_pos.mpr hb)
  have h₄ := mul_pos (sub_pos.mpr (he.trans (hv.trans (hk.trans hd)))) (sub_pos.mpr hd)
  linarith only [hh,mul_lt_mul h₁ h₂.le h₄ (h₃.trans h₁).le]

end SPR.N9.OuterOdds
end
