import SPR.N9.Pivot.Factors
import SPR.N9.Pivot.Decision

/-!
# The extra odd root compensates for the nonic leading term
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

namespace Fifth

variable {L : Layout} {S p : ℝ[X]} {K m Z o : ℝ} (h : Fifth L S p K m Z o)
local notation "G" => read p L.N L.n

include h


theorem at_last : Z * G Z ≤ wall L Z * discount L Z := by
  have h₁ := sub_pos.mpr (L.ud.trans h.dz)
  have h₂ := sub_pos.mpr (L.vd.trans h.dz)
  have h₃ := sub_pos.mpr (L.Nn.trans h.nz)
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr (L.ed.trans h.dz))
    (sub_pos.mpr (L.pe.trans_lt (L.ed.trans h.dz))))
    (sub_pos.mpr (L.sd.trans h.dz))) (sub_pos.mpr (L.iv.trans (L.vd.trans h.dz)))
  have ht : (Z-L.h)*(Z-L.k) ≤ (Z-L.d)^2 := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left (L.dx.trans (L.xy.trans L.yh)).le _)
      (sub_le_sub_left (L.dx.trans L.xk).le _) (sub_nonneg.mpr (L.ky.trans
        (L.yn.trans h.nz)).le) (sub_nonneg.mpr h.dz.le)
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left ht hp.le)
    (sub_le_sub_left L.Nl Z) (sub_nonneg.mpr h.lz.le) (mul_nonneg hp.le (sq_nonneg _))
  apply le_of_mul_le_mul_right _ h₃
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₂))
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · rw [← h.anchor (L.dp.trans h.dz) h.nz.ne' (L.Nn.trans h.nz).ne' (Or.inr rfl)]
    ring
  unfold wall discount
  field_simp

theorem estimate (hl : L.N < L.l)
    (hs : (L.d - L.u) * (L.d - L.v) ≤ (L.h - L.d) * (L.k - L.d)) : Estimate L G := by
  have hb := h.center_bound hl hs
  exact ⟨hb,h.earlier h.mass_bound hb h.at_last,h.rise_cross⟩

end Fifth

end
end SPR.N9.Pivot

