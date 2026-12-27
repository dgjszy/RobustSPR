import SPR.N9.Angle115.Ratios

/-!
# Read the actual leading gain at both contacts
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def short (t : ℝ) := (t-D.r)*(D.s-t)*(D.π-t)/(t*(D.c-t))

namespace Live
variable {D} (h : D.Live)
include h

theorem short_eq {t : ℝ} (ht : 0 < t) (hb : t ≤ D.b) (hr : t ≠ D.ρ)
    (hz : D.P t = 0) :
    D.short t = D.p * D.rent t * ((t-D.η)/(t-D.ρ)) := by
  have h₁ := sub_pos.mpr (hb.trans_lt D.bc)
  have h₂ := sub_pos.mpr (hb.trans_lt D.bh')
  have h₃ := sub_pos.mpr (hb.trans_lt (D.bj'.trans (D.jδ.trans D.δl)))
  have h₄ := sub_pos.mpr (hb.trans_lt D.bγ')
  have h₅ := sub_pos.mpr (hb.trans_lt (D.bν'.trans D.νδ))
  have h₆ := sub_ne_zero.mpr hr
  rw [h.upper] at hz
  unfold weak high odd at hz
  unfold short rent
  field_simp
  linear_combination hz

theorem short_strict : D.short D.b < D.short D.a := by
  have ha := h.short_eq D.athe D.ab'.le D.aρ.ne (by simp [P])
  have hb := h.short_eq (D.athe.trans D.ab') le_rfl (D.ρη.trans D.ηb).ne' (by simp [P])
  rw [ha,hb]
  obtain ⟨hv,hw⟩ := D.rent_falls
  have h₀ := mul_pos D.pp hv
  refine lt_trans (mul_lt_of_lt_one_right h₀ ?_) ?_
  · exact (div_lt_one (sub_pos.mpr (D.ρη.trans D.ηb))).mpr (sub_lt_sub_left D.ρη _)
  apply lt_trans (mul_lt_mul_of_pos_left hw D.pp)
  apply lt_mul_of_one_lt_right (mul_pos D.pp (hv.trans hw))
  rw [← neg_sub D.η, ← neg_sub D.ρ,neg_div_neg_eq]
  exact (one_lt_div (sub_pos.mpr D.aρ)).mpr (sub_lt_sub_right D.ρη _)

end Live

end
end SPR.N9.Twelve.Frame
