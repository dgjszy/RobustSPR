import SPR.N8.Intersection.Normalize
import SPR.N8.Reverse567.Catalogue

/-!
# Physical realization of the intersection bounds

Both residues are read from the same pivot. The scale c multiplies the
entire rational function, including its intercept at the last two contacts.
-/

namespace SPR.N8.Reverse567

open Intersection

noncomputable section

/-- Simultaneous bounds on a single scaled reading, in physical coordinates. -/
structure Prices (B : Frame) (w c V W X C : ℝ) : Prop where
  scale : 0 < c
  wp : 0 < W
  wv : W < V
  cp : 0 < C
  upper : c * B.m w B.v ≤ V
  lower : V + (B.x - B.v) * X ≤ c * B.m w B.x
  intercept : W < c * B.center w
  cost : C < c * (B.center w - B.m w B.n)
  sign : V < (B.l - B.x) * X

namespace Prices

variable {B : Frame} {w c V W X C : ℝ} (H : Prices B w c V W X C)

/-- The point U is the physical position of n. -/
def model : Model where
  E := B.n - B.v
  Z := B.n - B.x
  U := B.n
  L := B.l - B.n
  D := B.δ - B.n
  P := B.p - B.n
  Q := B.q - B.n
  V := V
  W := W
  C := C
  X := X
  zp := sub_pos.mpr B.xn
  ze := sub_lt_sub_left B.vx _
  zu := sub_le_self _ B.xp.le
  pp := sub_pos.mpr B.np'
  pd := sub_lt_sub_right (B.pN.trans B.Nδ) _
  dq := sub_lt_sub_right B.δq _
  ql := sub_lt_sub_right B.ql _
  wp := H.wp
  wv := H.wv
  cp := H.cp
  sign := by rw [add_comm (B.n - B.x), sub_add_sub_cancel, mul_comm X]; exact H.sign

def first (B : Frame) (w c : ℝ) := c * ((B.Y - w) * B.leftPole w)
def last (B : Frame) (w c : ℝ) := c * ((B.Y - w) * B.rightPole w)

theorem value (B : Frame) (w c t : ℝ) :
    first B w c / (B.n - t - (B.n - B.h)) + last B w c / (B.n - t + (B.l - B.n)) =
      c * B.m w t := by
  rw [sub_sub_sub_cancel_left, add_comm (B.n - t), sub_add_sub_cancel]
  unfold first last Frame.m Frame.M
  ring

theorem atCenter (B : Frame) (w c : ℝ) :
    last B w c / (B.l - B.n) - first B w c / (B.n - B.h) = c * B.m w B.n := by
  unfold first last Frame.m Frame.M
  rw [← neg_sub B.n B.h, div_neg]
  ring

include H

theorem left (F : Reduced B w) :
    first B w c / (B.n - B.h) * H.model.a (B.n - B.h) = c * ((B.Y - w) * B.fromLeft w B.n) := by
  rw [F.data.leftValue F.pivot]
  dsimp only [model, Model.a]
  rw [sub_add_sub_cancel, sub_add_sub_cancel,
    show 1 - (B.n - B.h) / B.n = B.h / B.n by have hn := B.np; field_simp; ring]
  unfold first Frame.massL
  ring

theorem right :
    last B w c / (B.l - B.n) * H.model.b = c * ((B.Y - w) * B.fromRight w B.n) := by
  rw [B.rightValue]
  dsimp only [model, Model.b]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    show 1 + (B.l - B.n) / B.n = B.l / B.n by have hn := B.np; field_simp; ring]
  unfold last Frame.massR
  ring

theorem costEq (F : Reduced B w) :
    first B w c / (B.n - B.h) * H.model.a (B.n - B.h) - last B w c / (B.l - B.n) * H.model.b =
      c * (B.center w - B.m w B.n) := by
  rw [H.left F, H.right, Frame.center, Frame.m, ← mul_sub, ← mul_sub,
    ← B.splitValue w F.data.strict_hn (B.ny.trans B.yl)]
  ring

/-- Apply the abstract result with both masses coming from the actual function. -/
theorem conclusion (F : Reduced B w) : H.model.Conclusion := by
  have hy := sub_pos.mpr (F.pivot.wi.trans B.iY)
  have hl : 0 < first B w c := mul_pos H.scale (mul_pos hy F.pivot.left)
  have hr : 0 < last B w c := mul_pos H.scale (mul_pos hy F.pivot.right)
  apply H.model.transfer (sub_pos.mpr F.data.strict_hn) (sub_lt_sub_left B.xh _) hl hr
  · exact (value B w c B.v).trans_le H.upper
  · change V + (B.n - B.v - (B.n - B.x)) * X ≤ _
    rw [sub_sub_sub_cancel_left]
    exact H.lower.trans_eq (value B w c B.x).symm
  · refine H.intercept.trans_eq ?_
    change c * B.center w = last B w c / (B.l - B.n) * (1 - H.model.b) -
      first B w c / (B.n - B.h) * (1 - H.model.a (B.n - B.h))
    linear_combination - H.costEq F - atCenter B w c
  · exact H.cost.trans_eq (H.costEq F).symm

end Prices

/-- Transfer the four readings (240) to the auxiliary pole (241).
No weak root of the physical polynomial is moved. -/
theorem Reduced.crossingTransfer {B : Frame} {w : ℝ} (F : Reduced B w)
    (a V W Ξ C : ℝ) (ha : 0 < a) (hw : 0 < W) (hv : W < V) (_hx : 0 < Ξ)
    (hc : 0 < C) (hu : a * B.m w B.v ≤ V)
    (hl : V + (B.x - B.v) * Ξ ≤ a * B.m w B.x)
    (hi : W < a * B.center w) (ht : C < a * (B.center w - B.m w B.n))
    (hs : V < (B.l - B.x) * Ξ) :
    let E := B.n - B.v
    let Z := B.n - B.x
    let L := B.l - B.n
    let D := B.δ - B.n
    let ν := (V - W + C) / E
    let g := Z * (Ξ * (Z + L) - V) / (Ξ * (Z + L) + ν * L)
    let R := (E - g) * (V + ν * L) / (L + g)
    let S := (E + L) * (V - ν * g) / (L + g)
    0 < g ∧ g < Z ∧ 0 < R ∧ 0 < S ∧
    Real.sqrt (S * g * (1 + L / B.n) / (L - D)) +
      Real.sqrt (C / D * (L + g)) <
      Real.sqrt (R * L * (1 - g / B.n) / (D + g)) := by
  have H : Prices B w a V W Ξ C := ⟨ha, hw, hv, hc, hu, hl, hi, ht, hs⟩
  exact H.conclusion F

end
end SPR.N8.Reverse567
