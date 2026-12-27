import SPR.N4.Synthesis

/-!
# Direct quartic synthesis from two vertices
-/

namespace SPR.N4.Direct

/-- Every strictly Hurwitz real monic quartic independent closed interval box,
including degenerate intervals, admits one monic exact-degree-four numerator
strictly positive real for every member at every real frequency. -/
theorem robustSPR : SPR.N4.RobustSPRStatement := SPR.N4.synthesis

end SPR.N4.Direct
