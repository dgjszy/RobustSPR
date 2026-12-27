import SPR.N8.Slope.Affine
import SPR.N8.Slope.Test

/-!
# Contradiction from the two affine inequalities
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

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
end SPR.N8.Slope
