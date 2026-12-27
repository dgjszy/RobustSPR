import SPR.N8.Join12.LocalRead
import SPR.N8.Join12.LocalOdd

/-!
# The physical price at η and its strict lower bounds
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem estimate_valid (he : B.π ≤ B.s) : Estimate12.Valid B.estimate :=
  ⟨H.estimate_order, div_pos H.Gp H.unitη_pos, H.θpos, H.estimate_one, H.estimate_two,
    H.estimate_shift, (H.normη_W B.ξ).trans_lt (div_lt_div_of_pos_right
      (H.gain_ξ he) H.unitη_pos), H.high_of_cross (H.cross_i.trans H.iv),
    H.high_of_cross (H.cross_i.trans H.ix), H.estimate_span he, H.estimate_position he,
    H.estimate_v, H.estimate_x⟩

theorem estimate_price : B.estimate.base.P = B.price B.η := by
  change B.estimate.τ * (B.G / B.unitη / B.estimate.W 0) = _
  rw [← normη_zero (B := B), H.normη_W, div_div_div_cancel_right₀ H.unitη_pos.ne']
  have ht := H.unitη_pos
  have hg := H.Gp
  have hn := sub_pos.mpr H.ηN
  simp only [Estimate12.Frame.τ, Frame.estimate, Frame.normη, Frame.θ, Frame.price, Frame.W,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  generalize h₀ : B.k - B.η = u
  change B.unitη = u at h₀
  rw [← h₀]
  field_simp

theorem estimate_Z : B.estimate.base.Z = (B.n - B.k) / (B.k - B.ξ) := by
  change (B.normη B.n - 1) / (1 - B.normη B.ξ) = _
  rw [← H.normη_one]
  simp only [Frame.normη, ← sub_div, sub_sub_sub_cancel_right,
    div_div_div_cancel_right₀ H.unitη_pos.ne']

theorem estimate_e : B.estimate.base.e = B.shift / (B.i - B.η) :=
  div_div_div_cancel_right₀ H.unitη_pos.ne' B.shift (B.i - B.η)

/-- The two lower price thresholds at η, obtained without moving an early contact. -/
theorem rate_η (he : B.π ≤ B.s) :
    min (3 / 2) (1 + B.shift / (B.i - B.η) * ((B.n - B.k) / (B.k - B.ξ)) / 2) < B.price B.η := by
  rw [← H.estimate_price, ← H.estimate_Z, ← H.estimate_e]
  exact (H.estimate_valid he).return_valid.rate

theorem eta_gt (he : B.π ≤ B.s) : 1 < B.price B.η :=
  (H.estimate_valid he).return_valid.price_gt.trans_eq H.estimate_price

theorem eta_span (he : B.π ≤ B.s) :
    (B.n - B.η) * (B.n - B.ξ) < (B.h - B.η) * (B.n - B.k + (B.n - B.ξ)) := by
  have h := (H.estimate_valid he).return_valid.h_min
  change B.normη B.n * (B.normη B.n - B.normη B.ξ) <
    B.normη B.h * (B.normη B.n - 1 + (B.normη B.n - B.normη B.ξ)) at h
  rw [← H.normη_one] at h
  simp only [Frame.normη, ← sub_div, sub_sub_sub_cancel_right, ← add_div, div_mul_div_comm] at h
  exact (div_lt_div_iff_of_pos_right (mul_pos H.unitη_pos H.unitη_pos)).mp h

theorem eta_lower (he : B.π ≤ B.s) :
    (B.k - B.η) * (B.n - B.η) / ((B.k - B.ξ) * (B.n - B.ξ)) * ((B.h - B.ξ) / (B.h - B.η)) <
      B.price B.η := by
  have Ht := (H.estimate_valid he).return_valid
  have hf : 0 < 1 - B.estimate.base.ξ / B.estimate.base.h :=
    sub_pos.mpr ((div_lt_one Ht.hp).mpr (Ht.ξ1.trans Ht.h1))
  have h := (mul_lt_mul_of_pos_right Ht.τ₂ hf).trans Ht.basic
  rw [← H.estimate_price]
  refine lt_of_eq_of_lt ?_ h
  change _ = B.normη B.n / ((1 - B.normη B.ξ) * (B.normη B.n - B.normη B.ξ)) *
    (1 - B.normη B.ξ / B.normη B.h)
  have hk := H.unitη_pos
  have hh := sub_pos.mpr (H.ηi.trans (H.ik.trans H.kh))
  have hx := sub_pos.mpr (H.ξi.trans H.ik)
  have hn := sub_pos.mpr (H.ξi.trans (H.ik.trans H.kn))
  have hu : 1 - B.normη B.ξ = (B.k - B.ξ) / B.unitη := by
    rw [← H.normη_one, Frame.normη, Frame.normη, ← sub_div, sub_sub_sub_cancel_right]
  rw [hu]
  simp only [Frame.normη, ← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ hk.ne']
  rw [show 1 - (B.ξ - B.η) / (B.h - B.η) = (B.h - B.ξ) / (B.h - B.η) by field_simp;ring]
  congr 1
  field_simp
  unfold Frame.unitη
  ring

end Valid

end
end SPR.N8.Data33
