import SPR.N8.ShiftShort11.Demand
import SPR.N8.ShiftShort11.Identify

/-!
# Exclusion of the short interval for a reversed pair
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

/-- The short comparison would give a negative value of a polynomial
nonnegative on each of the three subintervals. -/
theorem long_interval : 4 / 5 ≤ R.C := by
  by_contra! hc
  obtain ⟨a, A, B, he, ha, hb, hf⟩ := D.H.choice
  have hn := TurnTables11.short_nonneg D.H.Upos.le D.H.U1.le D.H.wp.le D.H.w1.le
    D.H.mp.le D.small_m a D.H.Cp.le hc
  rw [D.short_eq he ha hb hf] at hn
  have ht := mul_neg_of_neg_of_pos (D.short_negative hc.le) (D.turnD₁_pos ha hb)
  exact (mul_neg_of_neg_of_pos ht D.turnD₂_pos).not_ge hn

end Tilt

end
end SPR.N8.Tail33
