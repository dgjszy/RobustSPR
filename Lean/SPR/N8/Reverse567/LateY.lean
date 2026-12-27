import SPR.N8.Reverse567.Even

/-!
# Reading the seventh contact from the same two residues
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def rate (B : Frame) (w t : ℝ) :=
  (B.N - w) * B.G * B.f / (B.g * (B.O - w)) * ((t - B.ξ) / (t - B.η))

def changeY (B : Frame) (w : ℝ) :=
  (B.Y - w) / (B.y - w) - (B.Y - w) * B.M w B.y

def floorY (B : Frame) (w : ℝ) := B.rate w B.n * (B.δ-B.n)/(B.n-B.k)

theorem ky (B : Frame) : B.k < B.y := B.kγ.trans (B.γn.trans B.ny)
theorem kn (B : Frame) : B.k < B.n := B.kγ.trans B.γn
theorem yδ (B : Frame) : B.y < B.δ := B.yj.trans (B.jp.trans (B.pN.trans B.Nδ))
theorem nδ (B : Frame) : B.n < B.δ := B.ny.trans B.yδ
theorem iy (B : Frame) : B.i < B.y := B.ik.trans B.ky
theorem γy (B : Frame) : B.γ < B.y := B.γn.trans B.ny
theorem yl (B : Frame) : B.y < B.l := B.yj.trans B.jl

variable {w : ℝ} (P : B.Pivot w)

include P

theorem Pivot.ratePos : 0 < B.rate w B.n :=
  mul_pos (div_pos (mul_pos (mul_pos (sub_pos.mpr (P.wi.trans B.iN)) B.Gp) B.fp)
    (mul_pos B.gp (sub_pos.mpr (P.wi.trans B.iO))))
    (div_pos (sub_pos.mpr B.ξn) (sub_pos.mpr B.ηn))

theorem Pivot.rateLt : B.rate w B.n < B.rate w B.y := by
  apply mul_lt_mul_of_pos_left _
    (div_pos (mul_pos (mul_pos (sub_pos.mpr (P.wi.trans B.iN)) B.Gp) B.fp)
      (mul_pos B.gp (sub_pos.mpr (P.wi.trans B.iO))))
  rw [div_lt_div_iff₀ (sub_pos.mpr B.ηn) (sub_pos.mpr (B.ηn.trans B.ny))]
  linarith only [mul_pos (sub_pos.mpr B.ηξ) (sub_pos.mpr B.ny)]

theorem Pivot.floorPos : 0 < B.floorY w :=
  div_pos (mul_pos P.ratePos (sub_pos.mpr B.nδ)) (sub_pos.mpr B.kn)

include H

set_option maxHeartbeats 1000000 in
-- The y contact includes both true amplitudes and the common gain.
/-- Keep y−γ over y−n until after the gain comparison. -/
theorem Data.yExact :
    B.changeY w = B.rate w B.y * ((B.δ - B.y) / (B.y - B.k)) *
      ((B.y - B.γ) / (B.y - B.n)) * (B.liftE w B.y / (B.y - w)) := by
  have hw := sub_pos.mpr (P.wi.trans B.iy)
  have hh := H.strict_hn.trans B.ny
  have hb := (sub_neg.mpr hh).ne
  have hl := sub_pos.mpr B.yl
  have hc := sub_pos.mpr (B.ci.trans B.iy)
  have hξ := sub_pos.mpr (B.ξi.trans B.iy)
  have hη := sub_pos.mpr (B.ηn.trans B.ny)
  have hn := sub_pos.mpr B.ny
  have hk := sub_pos.mpr B.ky
  have hd := sub_pos.mpr (P.bounds.2.trans_lt B.ud)
  have hj := sub_pos.mpr (P.bounds.2.trans_lt B.uj)
  have hY := sub_pos.mpr (P.wi.trans B.iY)
  have hO := sub_pos.mpr (P.wi.trans B.iO)
  have hN := sub_pos.mpr (P.wi.trans B.iN)
  have hu := sub_pos.mpr (P.bounds.2.trans_lt B.uh)
  have hv := sub_pos.mpr (P.bounds.2.trans_lt B.ul)
  have hg := B.gp
  have hG := B.Gp
  have hy := B.yp
  have he : B.changeY w = (B.Y-w)*B.line w B.y/(B.y-w) := by
    rw [changeY,P.identity hh.ne B.yl]
    field_simp
  have hr := H.rowY
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.highE,Layout.lowH,
    Bool.false_eq_true,↓reduceIte] at hr
  rw [he]
  unfold line liftE rate W U
  field_simp
  linarith only [hr]

theorem Data.yLower : B.rate w B.n * ((B.δ - B.y) / (B.y - B.k)) < B.changeY w := by
  have hm := div_pos (sub_pos.mpr B.yδ) (sub_pos.mpr B.ky)
  have hr := mul_lt_mul_of_pos_right P.rateLt hm
  have h₁ := one_lt_div (sub_pos.mpr B.ny) |>.mpr (sub_lt_sub_left B.γn B.y)
  have h₂ := (one_lt_div (sub_pos.mpr (P.wi.trans B.iy))).mpr (H.lift P B.iy)
  rw [H.yExact P]
  have hp := mul_pos (P.ratePos.trans P.rateLt) hm
  exact (hr.trans (lt_mul_of_one_lt_right hp h₁)).trans
    (lt_mul_of_one_lt_right (mul_pos hp (zero_lt_one.trans h₁)) h₂)

end Frame

end
end SPR.N8.Reverse567
