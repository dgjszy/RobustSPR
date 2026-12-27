import SPR.N9.Rebate.Upper

/-!
# A strict quantitative bound for the actual reversed amplitude
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open Rebate

theorem flip_charge :
    (1 / L.x L.γ) / (1 / L.x L.h) + (1 / L.x L.γ) / (1 / L.x L.d) ≤
      1 / L.flip.x L.flip.d + 1 / L.flip.x L.flip.B := by
  change _ ≤ 1 / L.flip.x L.h⁻¹ + 1 / L.flip.x L.k⁻¹
  rw [L.x_flip (L.bp.trans L.bh),L.x_flip (L.bp.trans (L.bB.trans L.Bk))]
  simp only [one_div,inv_div,inv_div_inv]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (L.xdB.trans (L.x_lt L.Bk (L.kg.trans (L.gh.trans L.hq)))).le L.xγp.le)

/-- The prescribed gain chooses a single reading, and bounds the other one. -/
theorem refund (g : L.preferred) :
    L.flip.amp < cap ((1 / L.x L.γ) / (1 / L.x L.h) + (1 / L.x L.γ) / (1 / L.x L.d))
      (max 0 (1 - (2 * (1 / L.x L.h) - 1) / (1 / L.x L.γ))) := by
  have hp := one_div_pos.mpr L.xγp
  refine L.flip.amp_cap (add_pos (div_pos hp (one_div_pos.mpr L.xhp))
    (div_pos hp (one_div_pos.mpr L.xdp))).le (le_max_left _ _) L.flip_charge ?_
  rw [le_sub_comm]
  exact max_le (sub_pos.mpr (L.flip.xρη.trans L.flip.xη1)).le
    (sub_le_sub_left (L.flip_radius g) _)

end
end SPR.N9.Residues.Row
