import SPR.N9.Slant.Test
import SPR.N9.Slant.Affine

/-!
# Incompatibility of the two affine inequalities under the late separation
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

namespace Record

variable (R : Record)

theorem impossible (hk : R.k ≤ R.cap) : False := by
  obtain ⟨hf,hg⟩ := R.positive hk
  have hh := R.nonnegative hk
  unfold total at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (R.start hk) hg.le,
    mul_lt_mul_of_pos_right (R.finish hk) hf]

end Record

end
end SPR.N9.Slant

