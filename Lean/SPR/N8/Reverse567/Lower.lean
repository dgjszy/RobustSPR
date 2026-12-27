import SPR.N8.Reverse567.Transfer

/-!
# A positive lower bound independent of the last three contact positions
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def costN (B : Frame) (w : ℝ) := (B.Y-w)*(B.valueAt w B.n-B.M w B.n)

def lower (B : Frame) (w : ℝ) := (B.Y-w)/(B.γ-w)

variable {w : ℝ} (P : B.Pivot w)

include H P

theorem Data.yGap (hc : B.Curved) :
    B.changeY w < (B.Y - w) * (B.valueAt w B.n - B.M w B.y) := by
  have hy := sub_pos.mpr (P.wi.trans B.iY)
  have hv := one_div_lt_one_div_of_lt (sub_pos.mpr (P.wi.trans B.iγ))
    (sub_lt_sub_right B.γy w)
  have he := mul_lt_mul_of_pos_left (hv.trans (H.atN P hc)) hy
  unfold changeY
  rw [← mul_one_div]
  linarith only [he]

theorem Data.lowerN (hc : B.Curved) : B.floorY w < B.costN w := by
  have h₁ := H.yLower P
  have h₂ := H.yGap P hc
  have h₃ := mul_lt_mul_of_pos_left (H.step P) (sub_pos.mpr (P.wi.trans B.iY))
  have he : B.floorY w = B.step*(B.rate w B.n*((B.δ-B.y)/(B.y-B.k))) := by
    have hδ := sub_pos.mpr B.yδ
    have hk := sub_pos.mpr B.ky
    have hn := sub_pos.mpr B.kn
    unfold floorY Frame.step
    field_simp
  rw [he,costN]
  linarith only [h₃,mul_lt_mul_of_pos_left (h₁.trans h₂) B.stepPos]

theorem Data.lowerPole (hc : B.Curved) :
    B.lower w - (B.Y - w) * B.M w B.n < B.costN w := by
  have he := mul_lt_mul_of_pos_left (H.atN P hc) (sub_pos.mpr (P.wi.trans B.iY))
  unfold lower costN
  rw [← mul_one_div]
  linarith only [he]

end Frame

end
end SPR.N8.Reverse567
