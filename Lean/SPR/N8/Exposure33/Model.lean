import SPR.N8.Units33.Crossing

/-!
# A majorizing pair of early zeros with the same total as A
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)
def g₀ := B.A - B.s
def model (t : ℝ) := 1 + B.s * B.g₀ / (t * (t - B.A))
def change (t : ℝ) := 1 + (B.A - B.ρ - B.π + (B.s - B.ρ) * (B.s - B.π) / (t - B.s)) / (t - B.g₀)
def sec (u t : ℝ) := (t - u) * (u + t - B.s) * (B.s * B.g₀) / (u * (u - B.s) * t * (t - B.s))

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)
include H

theorem g₀p : 0 < B.g₀ := sub_pos.mpr (H.si.trans H.iA)
theorem g₀A : B.g₀ < B.A := sub_lt_self _ H.sp
theorem core_pos : 0 < B.A - B.ρ - B.π := by linarith only [H.iA, H.sum_lt]

theorem model_gt {t : ℝ} (ht : B.A < t) : 1 < B.model t :=
  lt_add_of_pos_right _ (div_pos (mul_pos H.sp H.g₀p)
    (mul_pos (H.Ap.trans ht) (sub_pos.mpr ht)))

theorem model_eq {t : ℝ} (ht : B.A < t) :
    B.model t = (t - B.s) * (t - B.g₀) / (t * (t - B.A)) := by
  have ht' := H.Ap.trans ht
  have ha := sub_pos.mpr ht
  unfold Frame.model Frame.g₀
  field_simp
  ring

theorem change_pos (he : B.π ≤ B.s) {t : ℝ} (ht : B.A < t) : 0 < B.change t := by
  have ha := sub_pos.mpr ((H.si.trans H.iA).trans ht)
  have hg := sub_pos.mpr (H.g₀A.trans ht)
  have hp := sub_nonneg.mpr he
  have hr := sub_pos.mpr (H.ρπ.trans_le he)
  have hc := H.core_pos
  unfold Frame.change
  positivity

theorem change_mono (he : B.π ≤ B.s) {u t : ℝ} (hu : B.A < u) (h : u ≤ t) :
    B.change t ≤ B.change u := by
  have ha := sub_pos.mpr ((H.si.trans H.iA).trans hu)
  have hg := sub_pos.mpr (H.g₀A.trans hu)
  have hp := sub_nonneg.mpr he
  have hr := sub_pos.mpr (H.ρπ.trans_le he)
  have hc := H.core_pos
  unfold Frame.change
  gcongr

theorem change_eq {t : ℝ} (ht : B.A < t) : B.phi t = B.model t * B.change t := by
  rw [H.model_eq ht]
  have ha := sub_pos.mpr ((H.si.trans H.iA).trans ht)
  have hg := sub_pos.mpr (H.g₀A.trans ht)
  have hu := sub_pos.mpr ht
  have hp := H.Ap.trans ht
  unfold Frame.phi Frame.change
  field_simp
  unfold Frame.g₀
  ring

end Valid

end
end SPR.N8.Data33
