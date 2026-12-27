import SPR.N8.Reverse567.Order

/-!
# A threefold bound on the third-contact tail

Compare E(i)/i⁴ and E(Y)/Y⁴. After removing the first increasing factor,
replace the last ratio by the preceding one. The elementary estimate
(1−z)(1+t)² ≥ 1 implies z ≤ 2t. This works also when b is near Y.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

private theorem two {a b c d : ℝ} (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : c < d) (he : b * c ^ 2 ≤ a * d ^ 2) :
    (b - a) * c ≤ 2 * b * (d - c) := by
  by_contra! hn
  have ht := mul_lt_mul_of_pos_right hn (pow_pos (hc.trans hd) 2)
  have hs := mul_pos hb (mul_pos (sq_pos_of_pos (sub_pos.mpr hd))
    (add_pos (mul_pos (by norm_num : (0:ℝ) < 2) (hc.trans hd)) hc))
  linarith only [ht,hs,mul_le_mul_of_nonneg_right he hc.le]

include H

set_option maxHeartbeats 600000 in
-- Two degree-four readings are compared after clearing both fourth powers.
/-- This comparison does not need to distinguish short and long b. -/
theorem Data.thirdTail :
    B.Y * (B.γ - B.b) < 3 * B.γ * (B.Y - B.π) := by
  have dρi := sub_pos.mpr B.ρi
  have dπi := sub_pos.mpr B.πi
  have diY := sub_pos.mpr B.iY
  have diγ := sub_pos.mpr B.iγ
  have diδ := sub_pos.mpr B.iδ
  have dρY := sub_pos.mpr B.ρY
  have dπY := sub_pos.mpr B.πY
  have dYγ := sub_pos.mpr B.Yγ
  have dYδ := sub_pos.mpr B.Yδ
  have dγδ := sub_pos.mpr B.γδ
  have hi := B.ip
  have hy := B.Yp
  have hp := B.πp
  have hg := B.γp
  have ht := H.e4 hi B.iY
  simp only [E,Layout.lowE,Layout.highE,sub_self,mul_zero,zero_mul,sub_zero] at ht
  have h₁ : ((B.Y-B.ρ)*B.i)*((B.Y-B.π)*B.i)*((B.γ-B.Y)*B.i)*((B.δ-B.Y)*B.i) ≤
      ((B.i-B.ρ)*B.Y)*((B.i-B.π)*B.Y)*((B.γ-B.i)*B.Y)*((B.δ-B.i)*B.Y) := by
    apply le_of_mul_le_mul_left _ B.fp
    linarith only [ht]
  have hr : (B.i-B.ρ)*B.Y < (B.Y-B.ρ)*B.i := by
    linarith only [mul_pos B.ρp diY]
  have h₂ : ((B.Y-B.π)*B.i)*((B.γ-B.Y)*B.i)*((B.δ-B.Y)*B.i) ≤
      ((B.i-B.π)*B.Y)*((B.γ-B.i)*B.Y)*((B.δ-B.i)*B.Y) := by
    apply le_of_mul_le_mul_left _ (mul_pos dρY hi)
    linarith only [h₁,mul_lt_mul_of_pos_right hr
      (mul_pos (mul_pos (mul_pos dπi hy) (mul_pos diγ hy)) (mul_pos diδ hy))]
  have hd : ((B.δ-B.i)*B.Y)*((B.γ-B.Y)*B.i) ≤
      ((B.δ-B.Y)*B.i)*((B.γ-B.i)*B.Y) := by
    linarith only [mul_pos (mul_pos diY dγδ) (mul_pos hi hy)]
  have h₃ : ((B.Y-B.π)*B.i)*((B.γ-B.Y)*B.i)^2 ≤ ((B.i-B.π)*B.Y)*((B.γ-B.i)*B.Y)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos dYδ hi)
    linarith only [mul_le_mul_of_nonneg_right h₂ (mul_pos dYγ hi).le,
      mul_le_mul_of_nonneg_left hd (mul_pos (mul_pos dπi hy) (mul_pos diγ hy)).le]
  have h₄ := two (mul_pos dπi hy) (mul_pos dπY hi) (mul_pos dYγ hi)
    (by linarith only [mul_pos hg diY] : (B.γ-B.Y)*B.i < (B.γ-B.i)*B.Y) h₃
  apply lt_of_mul_lt_mul_left _ (mul_pos hi diY).le
  linarith only [h₄,mul_pos (mul_pos hi diY) (mul_pos hy (sub_pos.mpr B.πb))]

end Frame

end
end SPR.N8.Reverse567
