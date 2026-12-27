import SPR.N9.Bend.Project

/-!
# A direct route from the second increase to both projected tests
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


/-- The two prices in (1640) use the physical upper and lower true roots. -/
def prices : Prop :=
  (1 - L.cut.D) * (1 - L.cut.Z) < (1 - L.cut.B) * (1 - L.cut.H) ∧
  (L.cut.H - L.cut.Z) * (1 / (L.cut.E - L.cut.B) +
    (L.cut.C - L.cut.X) / ((L.cut.X - L.cut.B) * (L.cut.C - L.cut.H))) < 1

/-- Split one comparison into two strictly positive summands at the same pair. -/
theorem compare_prices (ha : 0 < L.A₂) : L.prices := by
  have h (t : ℝ) (ha : L.a < t) (hf : t < L.f) :
      L.cut.atRoot (L.Y t) = L.rate t - L.rate L.a :=
    L.project ha hf.ne' (hf.trans L.fg).ne'
  have hZ : L.cut.atRoot L.cut.Z = L.rate L.Z - L.rate L.a :=
    L.project (L.ag.trans L.gZ) (L.fg.trans L.gZ).ne L.gZ.ne
  have hD : L.cut.atRoot L.cut.D = L.rate L.d - L.rate L.a :=
    h _ (L.aA.trans L.Ad) L.df
  have ho : L.cut.atRoot 1 = L.rate L.A - L.rate L.a := by
    simpa only [L.unit] using h _ L.aA (L.Ad.trans L.df)
  have hE : L.cut.atRoot L.cut.E = L.rate L.η - L.rate L.a := h _ L.aη L.ηf
  have hX : L.cut.atRoot L.cut.X = L.rate L.ξ - L.rate L.a := h _ L.aξ L.ξf
  have hC : L.cut.atRoot L.cut.C = L.rate L.c - L.rate L.a := h _ L.ac L.cf
  apply L.cut.both
  · rw [hD,ho,hE,hX,hC,hZ]
    unfold A₂ at ha
    linarith only [ha,step_left L.fg L.bc L.cf,step_left L.fg L.iA (L.Ad.trans L.df),
      step_left L.fg L.ξπ L.πf]
  · rw [hD,ho]
    linarith only [step_left L.fg L.Ad L.df]
  rw [hE,hX,hC]
  linarith only [step_left L.fg L.aη L.ηf,step_left L.fg (L.cu.trans L.uξ) L.ξf]

end Fan

end
end SPR.N9.Bend

