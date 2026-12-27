import SPR.N8.Envelope.Gains

/-!
# The physical frame supplies every hypothesis of the scalar bounds
-/

namespace SPR.N8.Envelope

noncomputable section

open Reverse567

namespace Axis

variable {B : Frame} {w : ℝ} (P : B.Pivot w) (H : B.Data) (C : B.Coefficients)

include P H C

/-- No new geometric assumptions are imposed by the change of units. -/
theorem valid : (read B w).Valid := by
  have ht := scale P
  have hv := sub_pos.mpr B.vx
  have hj := H.excessPos P C
  refine ⟨div_pos (sub_pos.mpr B.xn) ht, div_pos (sub_pos.mpr B.nδ) ht, div_pos hv ht,
    div_lt_div_of_pos_right (sub_lt_sub_left (B.iA.trans B.Av) B.x) ht,
    (div_lt_one ht).mpr (sub_lt_sub_left P.wi _),
    (one_lt_div ht).mpr (sub_lt_sub_right B.xk _),
    div_lt_div_of_pos_right (sub_lt_sub_right B.kY _) ht,
    div_lt_div_of_pos_right (sub_lt_sub_right B.Yγ _) ht, ?_,
    div_pos P.pw ht, div_pos (sub_pos.mpr P.pα) ht, div_pos (gap H) ht, ?_,
    op P C, sub_pos.mpr (H.chi P B.ix), ?_, loss P, reserve P C, debtCost P H,
    alpha P, gain P H, distance P H C, div_pos (sub_pos.mpr B.ηξ) ht,
    short P H C, width P H C, price P H C, x P, y P⟩
  · rw [n P]
    exact div_lt_div_of_pos_right (sub_lt_sub_right B.γn _) ht
  · rw [J]
    exact div_pos hj ht
  · exact div_pos (mul_pos (sub_pos.mpr B.αρ) (sub_pos.mpr (B.αρ.trans B.ρπ)))
      (sq_pos_of_pos ht)

omit H C

theorem lower : 1 / (read B w).n < B.lower w := by
  have ht := scale P
  have hn := sub_pos.mpr (wn P)
  have hg := sub_pos.mpr (P.wi.trans B.iγ)
  rw [n P, Frame.lower, one_div_div]
  exact div_lt_div₀ (sub_lt_sub_right B.xY _) (sub_lt_sub_right B.γn _).le
    (sub_pos.mpr (P.wi.trans B.iY)).le hg

include H C

theorem ceiling : B.ceilingV w < (read B w).V := by
  have ht := scale P
  have hv := sub_pos.mpr B.vδ
  have hy := sub_pos.mpr B.xY
  have hp := sub_pos.mpr (H.oneE P C)
  rw [Scene.V, ratioE P, c, Frame.ceilingV]
  change _ < 1 - (B.x - B.v) / (B.x - w) * _ / (_ + (B.x - B.v) / (B.x - w))
  rw [← add_div, sub_add_sub_cancel]
  field_simp
  linarith only [mul_pos hy hp]

end Axis

end
end SPR.N8.Envelope
