import SPR.N9.BodyTangent.Jet
import SPR.N9.CutPrice.Bend

/-!
# Negative second divided difference of the actual quartic
-/
namespace SPR.N9.BodyTangent.Frame
noncomputable section
open Polynomial SPR.N8 Filter Topology

variable (P : Frame) {W H : ℝ[X]} {b : ℝ}

/-- The second difference has a sign forced by the same two contacts. -/
theorem negative (hw : Middle.Width W) (hb : 0 < b)
    (hu : P.reading H W b P.u) (hv : P.reading H W b P.v)
    (hn : ∀ᶠ y in 𝓝 P.v, b * P.numerator y * W.eval y ≤ P.denominator y * H.eval y)
    (hd : H.natDegree ≤ 4) (hl : P.live W) : CutPrice.bend H P.u P.v < 0 := by
  have hm := P.combined hw hl
  rw [← P.quotient hw hb hu hv] at hm
  have hj := P.pin_rate hw hb hv hn
  rw [show P.B - P.A - mean W P.v = -(P.v * Middle.slope H P.v) by linarith only [hj]] at hm
  have hp := P.high hw hb hv
  have ht := P.vp
  have hq := (H.hasDerivAt P.v).unique (CutPrice.slope_at hd P.v)
  unfold Middle.slope gap at hm
  rw [hq] at hm
  field_simp at hm
  apply neg_of_mul_neg_right _ (sq_nonneg (P.u - P.v))
  rw [← CutPrice.second hd]
  linarith only [hm]

end
end SPR.N9.BodyTangent.Frame
