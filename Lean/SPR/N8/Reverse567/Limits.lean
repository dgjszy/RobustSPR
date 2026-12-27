import SPR.N8.Reverse567.Middle

/-!
# Simultaneous upper and lower bounds for the two middle readings
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def m (B : Frame) (w t : ℝ) := (B.Y-w)*B.M w t

variable {w : ℝ} (P : B.Pivot w)

include P

theorem Pivot.oddPos : 0 < B.oddRatio w B.x :=
  mul_pos (div_pos (mul_pos B.Gp (sub_pos.mpr (P.wi.trans B.iN)))
    (mul_pos B.gp (sub_pos.mpr (P.wi.trans B.i_n))))
    (div_pos (sub_pos.mpr (B.ξi.trans B.ix))
      (sub_pos.mpr (B.ηA.trans (B.Av.trans B.vx))))

include H

theorem Data.vUpper : B.m w B.v < B.vBound w := by
  have hw := sub_pos.mpr (P.bounds.2.trans_lt B.uv)
  have hY := sub_pos.mpr (P.wi.trans B.iY)
  have hO := sub_pos.mpr (P.wi.trans B.iO)
  have hδ := sub_pos.mpr (P.wi.trans B.iδ)
  have hN := sub_pos.mpr (P.wi.trans B.iN)
  have dvN := sub_pos.mpr B.vN
  have dvY := sub_pos.mpr B.vY
  have dvO := sub_pos.mpr B.vO
  have dvδ := sub_pos.mpr B.vδ
  have h₁ : (B.δ-w)/(B.δ-B.v) < (B.N-w)/(B.N-B.v) := by
    rw [div_lt_div_iff₀ dvδ dvN]
    linarith only [mul_pos hw (sub_pos.mpr B.Nδ)]
  have h₂ : 1 < (B.v-B.i)/(B.v-B.A) :=
    (one_lt_div (sub_pos.mpr B.Av)).mpr (sub_lt_sub_left B.iA _)
  have h₃ := H.chi P (B.iA.trans B.Av)
  have h₄ : (B.Y-B.v)/(B.Y-w)*((B.O-B.v)/(B.O-w))*((B.δ-w)/(B.δ-B.v)) < B.line w B.v := by
    rw [H.vExact P]
    have hh := h₃.trans (lt_mul_of_one_lt_right (zero_lt_one.trans h₃) h₂)
    exact mul_lt_mul_of_pos (mul_lt_mul_of_pos_right
      (lt_mul_of_one_lt_left (by positivity) hh) (by positivity)) h₁ (by positivity) (by positivity)
  rw [P.identity B.vh.ne' B.vl] at h₄
  unfold m vBound
  field_simp at h₄ ⊢
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith only [h₄]

set_option maxHeartbeats 700000 in
-- Clear the five physical ratios at the lower odd contact.
theorem Data.xLower : B.xBound w < B.m w B.x := by
  have hw := sub_pos.mpr (P.wi.trans B.ix)
  have hY := sub_pos.mpr (P.wi.trans B.iY)
  have hO := sub_pos.mpr (P.wi.trans B.iO)
  have hn := sub_pos.mpr (P.wi.trans B.i_n)
  have hp := P.oddPos
  have dxk := sub_pos.mpr B.xk
  have dix := sub_pos.mpr B.ix
  have dxY := sub_pos.mpr B.xY
  have dxn := sub_pos.mpr B.xn
  have dxO := sub_pos.mpr B.xO
  have he : B.oddRatio w B.x * ((B.x-B.i)/(B.k-B.x)) * ((B.Y-B.x)/(B.Y-w)) *
      ((B.O-B.x)/(B.O-w)) * ((B.n-w)/(B.n-B.x)) < -B.line w B.x := by
    rw [H.xExact P]
    have hh := lt_mul_of_one_lt_left hp (H.chi P B.ix)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hh (by positivity)) (by positivity))
      (by positivity)) (by positivity)
  rw [P.identity B.xh.ne' B.xl] at he
  unfold m xBound
  field_simp at he ⊢
  linarith only [he]

end Frame

end
end SPR.N8.Reverse567
