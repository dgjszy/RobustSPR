import SPR.N8.Exposure33.Physical
import SPR.N8.High33.Long

/-!
# The long angle comparison at the first upper odd root
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem long_ξ (he : B.π ≤ B.s) : 2 * B.x - B.ξ < B.δ := by
  have hh := (H.tail_valid H.pivot_ξ).angular_long (H.angular he)
  change 1 < (B.δ - B.ξ) / B.scale B.ξ - 1 at hh
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (H.scale_pos H.pivot_ξ)] at hh
  unfold Frame.scale at hh
  linarith only [hh]

/-- The strict gain at ξ applies to the second word, and also to
the first word if its upper even root precedes s. -/
theorem gain_ξ (he : B.π ≤ B.s) : B.W B.ξ < B.G := by
  by_contra! hg
  exact ((H.tail_valid H.pivot_ξ).angular_long (H.angular he)).not_ge
    (H.force_short H.pivot_ξ hg (H.turn_ξ he)).le

end Valid

end
end SPR.N8.Data33
