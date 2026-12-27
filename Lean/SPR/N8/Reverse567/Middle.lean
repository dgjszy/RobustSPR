import SPR.N8.Reverse567.AtU
import SPR.N8.Reverse567.LateY

/-!
# The same chord at the two intermediate contacts
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def χ (B : Frame) (w t : ℝ) := B.W w * B.U t * (t-B.α) / (B.G*t)

def oddRatio (B : Frame) (w t : ℝ) :=
  B.G * (B.N - w) / (B.g * (B.n - w)) * ((t - B.ξ) / (t - B.η))

def vBound (B : Frame) (w : ℝ) :=
  1 - (B.Y - B.v) * (B.O - B.δ) / ((B.O - w) * (B.δ - B.v))

def xBound (B : Frame) (w : ℝ) :=
  (B.Y - w) / (B.x - w) + (B.Y - B.x) / (B.x - w) * ((B.x - B.i) / (B.k - B.x)) *
    B.oddRatio w B.x * ((B.O - B.x) / (B.O - w)) * ((B.n - w) / (B.n - B.x))

theorem uv (B : Frame) : B.u < B.v := B.uA.trans B.Av
theorem ix (B : Frame) : B.i < B.x := B.iA.trans (B.Av.trans (B.vd.trans B.dx))
theorem xY (B : Frame) : B.x < B.Y := B.xk.trans B.kY
theorem xO (B : Frame) : B.x < B.O := B.xY.trans B.YO
theorem xn (B : Frame) : B.x < B.n := B.xk.trans B.kn
theorem vδ (B : Frame) : B.v < B.δ := B.vY.trans B.Yδ
theorem vx (B : Frame) : B.v < B.x := B.vd.trans B.dx
theorem xh (B : Frame) : B.x < B.h := B.xk.trans_le B.kh
theorem xl (B : Frame) : B.x < B.l := B.xh.trans B.hl

variable {w t : ℝ} (P : B.Pivot w)

include H P

theorem Data.chi (ht : B.i < t) : 1 < B.χ w t := by
  have h₁ := H.gainProduct P ht
  have h₂ := P.wi.trans ht
  have h₃ := mul_pos (mul_pos P.ws (Upos (B.si.trans ht))) B.αp
  rw [χ,one_lt_div (mul_pos B.Gp (B.ip.trans ht))]
  apply lt_of_mul_lt_mul_left _ P.pw.le
  linarith only [mul_lt_mul_of_pos_right h₁ (B.ip.trans ht),mul_lt_mul_of_pos_left h₂ h₃]

set_option maxHeartbeats 1000000 in
-- The v identity clears both physical amplitude scales.
/-- The fifth row has the same upper odd amplitude as the fourth. -/
theorem Data.vExact :
    B.line w B.v = B.χ w B.v * ((B.v - B.i) / (B.v - B.A)) *
      ((B.Y - B.v) / (B.Y - w)) * ((B.O - B.v) / (B.O - w)) * ((B.N - w) / (B.N - B.v)) := by
  have ht := sub_pos.mpr (B.ξA.trans B.Av)
  have hc := sub_pos.mpr B.cv
  have ha := sub_pos.mpr B.Av
  have hv := B.vp
  have hg := B.Gp
  have hd := sub_pos.mpr (P.bounds.2.trans_lt B.ud)
  have hj := sub_pos.mpr (P.bounds.2.trans_lt B.uj)
  have hY := sub_pos.mpr (P.wi.trans B.iY)
  have hO := sub_pos.mpr (P.wi.trans B.iO)
  have hN := sub_pos.mpr (P.wi.trans B.iN)
  have hu := sub_pos.mpr (P.bounds.2.trans_lt B.uh)
  have hl := sub_pos.mpr (P.bounds.2.trans_lt B.ul)
  have dvh := sub_pos.mpr B.vh
  have dvl := sub_pos.mpr B.vl
  have dvN := sub_pos.mpr B.vN
  have hr := H.rowV
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.lowE,Layout.highH,
    Bool.false_eq_true,↓reduceIte] at hr
  unfold line χ W U
  field_simp
  linarith only [hr]

set_option maxHeartbeats 1000000 in
-- Cancellation at x also requires the ratio of the two odd scales.
/-- The sixth row instead touches the lower odd endpoint. -/
theorem Data.xExact :
    -B.line w B.x = B.χ w B.x * B.oddRatio w B.x * ((B.x - B.i) / (B.k - B.x)) *
      ((B.Y - B.x) / (B.Y - w)) * ((B.O - B.x) / (B.O - w)) * ((B.n - w) / (B.n - B.x)) := by
  have ht := sub_pos.mpr (B.ξi.trans B.ix)
  have hc := sub_pos.mpr (B.ci.trans B.ix)
  have ha := sub_pos.mpr (B.ηA.trans (B.Av.trans B.vx))
  have hv := B.xp
  have hg := B.Gp
  have hg' := B.gp
  have hd := sub_pos.mpr (P.bounds.2.trans_lt B.ud)
  have hj := sub_pos.mpr (P.bounds.2.trans_lt B.uj)
  have hY := sub_pos.mpr (P.wi.trans B.iY)
  have hO := sub_pos.mpr (P.wi.trans B.iO)
  have hN := sub_pos.mpr (P.wi.trans B.iN)
  have hn := sub_pos.mpr (P.wi.trans B.i_n)
  have hu := sub_pos.mpr (P.bounds.2.trans_lt B.uh)
  have hl := sub_pos.mpr (P.bounds.2.trans_lt B.ul)
  have dxh := sub_pos.mpr B.xh
  have dxl := sub_pos.mpr B.xl
  have dxk := sub_pos.mpr B.xk
  have dxn := sub_pos.mpr B.xn
  have hr := H.rowX
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.lowE,Layout.lowH,
    Bool.false_eq_true,↓reduceIte] at hr
  unfold line χ W U oddRatio
  field_simp
  linarith only [hr]

end Frame

end
end SPR.N8.Reverse567
