import SPR.N9.FreeBounds.Second
import SPR.N9.FreeCalc.Axes

/-!
# The risk fraction is increasing along its shared coordinate
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem risk_mono {x X z : ℝ} (hx : 0 ≤ x) (hu : x ≤ X) (hz : z ≤ 1) :
    (x + z) / (1 + x) ≤ (X + z) / (1 + X) := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hx)
    (add_pos_of_pos_of_nonneg one_pos (hx.trans hu))]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz)]

theorem risk_lower (p : Gaps) (h : Fits v t) (r : First f t) :
    val (axes v f p).risk ≤ t.risk := by
  have hp := add_pos_of_pos_of_nonneg one_pos (nn v.q)
  have hb := ratio_lower r.a.le r.W t.wp
  have hz := risk_mono (nn _) h.q ((div_lt_one t.wp).mpr t.head).le
  have hu := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr t.wo.le)
  refine (ratio_lower (prod_lower (diff_lower unit.le r.W t.wo.le)
    (addL le_rfl hb)) (prod_upper (addU unit.ge le_rfl) r.I t.ip.le)
    (mul_pos hp t.ip)).trans ?_
  rw [t.risk_eq,mul_comm t.i (1 + t.Q),← div_div,← div_div]
  rw [← mul_div_assoc,← mul_div_assoc] at hu
  exact div_le_div_of_nonneg_right hu t.ip.le


end SPR.N9.FreeCells
end
