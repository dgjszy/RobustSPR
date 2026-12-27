import SPR.N8.Units33.AtW

/-!
# The unique crossing of the early factor with the constant one
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)

def M := B.c + B.ξ - B.r - B.s
def cross := B.s + (B.s - B.c) * (B.s - B.ξ) / B.M

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem expand_U {t : ℝ} (ht : B.s < t) :
    (B.U t - 1) * ((t - B.c) * (t - B.ξ)) = B.M * (t - B.s) - (B.s - B.c) * (B.s - B.ξ) := by
  have hc := sub_pos.mpr (H.cs.trans ht)
  have hx := sub_pos.mpr (H.xs.trans ht)
  unfold Frame.U Frame.M
  field_simp
  ring

theorem Mpos : 0 < B.M := by
  have he := mul_pos (sub_pos.mpr H.high) (mul_pos (sub_pos.mpr H.cw) (sub_pos.mpr H.ξw))
  rw [H.expand_U H.sw] at he
  exact pos_of_mul_pos_left ((mul_pos (sub_pos.mpr H.cs) (sub_pos.mpr H.xs)).trans
    (sub_pos.mp he)) (sub_pos.mpr H.sw).le

theorem cross_gt : B.s < B.cross :=
  lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr H.cs) (sub_pos.mpr H.xs)) H.Mpos)

theorem unit_cross {t : ℝ} (ht : B.s < t) :
    B.U t = 1 + B.M * (t - B.cross) / ((t - B.c) * (t - B.ξ)) := by
  apply sub_eq_iff_eq_add'.mp
  rw [eq_div_iff (mul_pos (sub_pos.mpr (H.cs.trans ht))
    (sub_pos.mpr (H.xs.trans ht))).ne', H.expand_U ht, Frame.cross]
  have hm := H.Mpos
  field_simp
  ring

theorem cross_lt : B.cross < B.w := by
  have h := H.high
  rw [H.unit_cross H.sw] at h
  have hv : 0 < B.M * (B.w - B.cross) / ((B.w - B.c) * (B.w - B.ξ)) := by linarith only [h]
  rw [lt_div_iff₀ (mul_pos (sub_pos.mpr H.cw) (sub_pos.mpr H.ξw)), zero_mul] at hv
  exact sub_pos.mp (pos_of_mul_pos_right hv H.Mpos.le)

theorem cross_i : B.cross < B.i := H.cross_lt.trans H.wi

theorem high_of_cross {t : ℝ} (ht : B.cross < t) : 1 < B.U t := by
  have hs := H.cross_gt.trans ht
  rw [H.unit_cross hs]
  exact lt_add_of_pos_right _ (div_pos (mul_pos H.Mpos (sub_pos.mpr ht))
    (mul_pos (sub_pos.mpr (H.cs.trans hs)) (sub_pos.mpr (H.xs.trans hs))))

theorem cross_gain : B.W B.cross < B.G := by
  by_contra! h
  have he : B.U B.cross = 1 := by
    rw [H.unit_cross H.cross_gt, sub_self, mul_zero, zero_div, add_zero]
  have hp : Pivot B B.cross := ⟨(H.xs.trans H.cross_gt).le, H.cross_i⟩
  apply H.impossible_pivot hp H.cross_gt he.le
  rw [he]
  exact (div_le_one (H.W_pos H.cross_i.le)).mpr h

end Valid

end
end SPR.N8.Data33
