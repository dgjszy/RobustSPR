import SPR.N8.Reverse567.Limits
import SPR.N8.Reverse567.Tail

/-!
# Strengthen the last-row cost for the crossing inequalities (240)
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def extraCost (B : Frame) (w : ℝ) := B.lower w-(B.Y-w)/(B.n-w)

def crossingCost (B : Frame) (w : ℝ) :=
  B.rate w B.n * (B.δ - B.γ) / (B.n - B.k) + B.extraCost w

variable {w : ℝ} (P : B.Pivot w)

include P

theorem Pivot.extra : 0 < B.extraCost w := by
  rw [extraCost,lower,sub_pos]
  exact div_lt_div_of_pos_left (sub_pos.mpr (P.wi.trans B.iY))
    (sub_pos.mpr (P.wi.trans B.iγ)) (sub_lt_sub_right B.γn _)

theorem Pivot.cost : 0 < B.crossingCost w :=
  add_pos (div_pos (mul_pos P.ratePos (sub_pos.mpr B.γδ)) (sub_pos.mpr B.kn)) P.extra

include H

theorem Data.yTight :
    B.rate w B.n * ((B.δ - B.y) / (B.y - B.k)) * ((B.δ - B.γ) / (B.δ - B.n)) < B.changeY w := by
  have hm := div_pos (sub_pos.mpr B.yδ) (sub_pos.mpr B.ky)
  have hr := mul_lt_mul_of_pos_right P.rateLt hm
  have h₁ : (B.δ-B.γ)/(B.δ-B.n) < (B.y-B.γ)/(B.y-B.n) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr B.nδ) (sub_pos.mpr B.ny)]
    linarith only [mul_pos (sub_pos.mpr B.yδ) (sub_pos.mpr B.γn)]
  have h₂ := (one_lt_div (sub_pos.mpr (P.wi.trans B.iy))).mpr (H.lift P B.iy)
  rw [H.yExact P]
  have hp := mul_lt_mul_of_pos hr h₁ (mul_pos P.ratePos hm)
    (div_pos (sub_pos.mpr B.γy) (sub_pos.mpr B.ny))
  exact hp.trans (lt_mul_of_one_lt_right
    (mul_pos (mul_pos (P.ratePos.trans P.rateLt) hm)
      (div_pos (sub_pos.mpr B.γy) (sub_pos.mpr B.ny))) h₂)

theorem Data.costTight (hc : B.Curved) : B.crossingCost w < B.costN w := by
  have hw := P.wi.trans B.iY
  have hy := sub_pos.mpr hw
  have h₁ : B.changeY w+B.extraCost w <
      (B.Y-w)*(B.valueAt w B.n-B.M w B.y) := by
    have h₀ := div_lt_div_of_pos_left hy
      (sub_pos.mpr (P.wi.trans B.i_n)) (sub_lt_sub_right B.ny w)
    have h₂ := mul_lt_mul_of_pos_left (H.atN P hc) hy
    rw [mul_one_div] at h₂
    unfold changeY extraCost lower
    linarith only [h₀,h₂]
  have he : B.crossingCost w =
      B.step*(B.rate w B.n*((B.δ-B.y)/(B.y-B.k))*((B.δ-B.γ)/(B.δ-B.n))) + B.extraCost w := by
    have hδ := sub_pos.mpr B.yδ
    have hk := sub_pos.mpr B.ky
    have hn := sub_pos.mpr B.kn
    have ht := sub_pos.mpr B.nδ
    unfold crossingCost Frame.step
    field_simp
  have h₃ := mul_lt_mul_of_pos_left (H.step P) hy
  rw [he,costN]
  linarith only [h₃,mul_lt_mul_of_pos_left h₁ B.stepPos,
    mul_lt_mul_of_pos_left (H.yTight P) B.stepPos,lt_mul_of_one_lt_left P.extra B.stepGt]

end Frame

end
end SPR.N8.Reverse567
