import SPR.N8.Units33.Low

/-!
# The gain at the first contact on quadrant three
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem pivot_w : Pivot B B.w := ⟨H.ξw.le, H.wi⟩
theorem pivot_π : Pivot B B.π := ⟨H.xp.le, H.pi⟩
theorem pivot_ξ : Pivot B B.ξ := ⟨le_rfl, H.ξi⟩

set_option maxHeartbeats 1000000 in
-- Clear all physical root factors in the contact identity.
theorem gain_at_w : B.G = B.W B.w * B.U B.w * ((B.i - B.w) / (B.A - B.w)) := by
  have hd := sub_pos.mpr (H.wi.trans H.id')
  have hj := sub_pos.mpr (H.wi.trans H.ij)
  have hn := sub_pos.mpr (H.wi.trans H.iN)
  have hc := sub_pos.mpr H.cw
  have hx := sub_pos.mpr H.ξw
  have ha := sub_pos.mpr (H.wi.trans H.iA)
  have e := H.atW
  unfold Frame.Q Frame.X Frame.L Frame.C Frame.plus at e
  unfold Frame.W Frame.U
  field_simp
  linarith only [e]

theorem gain_small : (B.tail B.w).β < B.U B.w := by
  change B.G / B.W B.w < _
  rw [div_lt_iff₀ (H.W_pos H.wi.le), H.gain_at_w, mul_comm (B.U B.w)]
  exact mul_lt_of_lt_one_right (mul_pos (H.W_pos H.wi.le) (H.Upos H.sw))
    ((div_lt_one (sub_pos.mpr (H.wi.trans H.iA))).mpr (sub_lt_sub_right H.iA _))

/-- The low branch is impossible on either word, independently of π versus s. -/
theorem high : 1 < B.U B.w := by
  by_contra! he
  exact H.impossible_pivot H.pivot_w H.sw he H.gain_small.le

end Valid

end
end SPR.N8.Data33
