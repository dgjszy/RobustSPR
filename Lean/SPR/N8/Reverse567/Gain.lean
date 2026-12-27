import SPR.N8.Reverse567.Exclude
import SPR.N8.Reverse567.Scale

/-!
# The strict price reversal is impossible at the second weak root
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

theorem Wpos {w : ℝ} (hw : w ≤ B.u) : 0 < B.W w := by
  have hh := sub_pos.mpr (hw.trans_lt B.uh)
  have hy := sub_pos.mpr (hw.trans_lt B.uY)
  have hl := sub_pos.mpr (hw.trans_lt B.ul)
  have ho := sub_pos.mpr (hw.trans_lt B.uO)
  have hd := sub_pos.mpr (hw.trans_lt B.ud)
  have hj := sub_pos.mpr (hw.trans_lt B.uj)
  have hn := sub_pos.mpr (hw.trans_lt B.uN)
  unfold W
  positivity

theorem Upos {t : ℝ} (ht : B.s < t) : 0 < B.U t :=
  div_pos (mul_pos (sub_pos.mpr (B.rs.trans ht)) (sub_pos.mpr ht))
    (mul_pos (sub_pos.mpr (B.cs.trans ht)) (sub_pos.mpr (B.ξs.trans ht)))

include H

/-- Exclusion of (261), including all equality cases in the auxiliary splits. -/
theorem Data.sPrice (hu : 1 < B.U B.u) : B.G ≤ B.price B.s := by
  by_contra! hh
  obtain ⟨A,ha⟩ := H.normal hh hu
  exact ha.exclude

set_option maxHeartbeats 800000 in
-- The corner identity clears the full product of eight root factors.
/-- The u row gives the other comparison strictly, even if U(u)=1. -/
theorem Data.uPrice : B.G < B.price B.u * B.U B.u := by
  have hn := H.rowU
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.lowE,Layout.highH,
    Bool.false_eq_true,↓reduceIte] at hn
  have dud := sub_pos.mpr B.ud
  have duj := sub_pos.mpr B.uj
  have duN := sub_pos.mpr B.uN
  have duA := sub_pos.mpr B.uA
  have dξu := sub_pos.mpr B.ξu
  have hc := sub_pos.mpr (B.cs.trans B.su)
  have hu := B.up
  have he : B.G = B.price B.u * B.U B.u * ((B.i-B.u)/(B.A-B.u)) := by
    unfold price W U
    field_simp
    linarith only [hn]
  rw [he]
  have hp : 0 < B.price B.u := mul_pos (Wpos le_rfl)
    (sub_pos.mpr ((div_lt_one B.up).mpr B.αu))
  exact mul_lt_of_lt_one_right (mul_pos hp (Upos B.su))
    ((div_lt_one duA).mpr (sub_lt_sub_right B.iA _))

end Frame

end
end SPR.N8.Reverse567
