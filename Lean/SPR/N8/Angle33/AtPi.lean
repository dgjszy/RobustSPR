import SPR.N8.Angle33.Transfer
import SPR.N8.GainPrice33.Scaled

/-!
# The gain at the second upper even root for both words
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

omit H in
theorem pi_root : (B.tail B.π).r = B.ρ / B.scale B.π := by
  change (B.i - B.π) / B.scale B.π - B.gap / B.scale B.π = _
  rw [← sub_div, Frame.gap]
  ring

theorem at_pi (hc : (B.tail B.π).C < 1) : (B.tail B.π).AtPi := by
  have hs := H.scale_pos H.pivot_π
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [pi_root]
    exact div_pos H.ρp hs
  · rw [pi_root]
    exact div_le_div_of_nonneg_right H.ρπ.le hs.le
  · rw [pi_root]
    change B.ρ * B.π / B.scale B.π ^ 2 = B.ρ / B.scale B.π * (B.π / B.scale B.π)
    rw [div_mul_div_comm, sq]

/-- Both remaining words force the same strict gain at π. -/
theorem gain_pi : B.W B.π < B.G := by
  by_contra! hg
  have p := H.pivot_π
  have he := H.turn_le p le_rfl (H.Ax.trans H.xp') (H.pN.trans (H.Nd.trans H.dq)).le
  have hc := H.force_short p hg he
  have hx := H.tail_high p H.ix.le hg
  rw [H.coord_one p] at hx
  exact (H.tail_valid p).no_pi (H.at_pi hc) (H.tail_steep p hg he)
    (H.tail_high p H.iv.le hg).le hx.le (H.tail_high p (H.ix.trans H.xy).le hg).le

end Valid

end
end SPR.N8.Data33
