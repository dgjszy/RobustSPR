import SPR.N9.Spur.Distance

/-!
# The changed leading gain and the unchanged large-radius lower bound
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Interp

variable {B : Data} (I : Interp B)

/-- Cancellation of the constant term against its value at the upper contact. -/
theorem limit :
    (B.u - I.β) * Distance.denom (B.y - B.v) (B.x - B.v) (B.v - B.u) B.v ≤
      (B.y - B.v) * (B.x - B.v) * B.v := by
  unfold Distance.denom
  linarith only [mul_le_mul_of_nonneg_right I.distance B.upos.le,I.charge]

theorem narrow (hs : B.y - B.v + (B.v - B.u) < B.v) : B.u - I.β < B.x - B.v :=
  Distance.fence (sub_pos.mpr B.vy) (sub_pos.mpr B.vx) (sub_pos.mpr B.uv) hs I.limit

theorem paid : B.u - I.β < B.x - B.v + I.fee / B.v := by
  rcases lt_or_ge (B.y - B.v + (B.v - B.u)) B.v with hs|hs
  · exact (I.narrow hs).trans (lt_add_of_pos_right _ (div_pos I.fee_pos B.vpos))
  have ha := sub_pos.mpr B.vy
  have hb := sub_pos.mpr B.vx
  have hd := sub_pos.mpr B.uv
  have ht : 0 < B.y - B.v + (B.x - B.v) + (B.v - B.u) := by linarith
  apply lt_of_mul_lt_mul_right _ ht.le
  have h := mul_le_mul_of_nonneg_left
    (show B.v ≤ B.y - B.v + (B.x - B.v) + (B.v - B.u) by linarith)
    (div_pos I.fee_pos B.vpos).le
  rw [div_mul_cancel₀ _ B.vpos.ne'] at h
  linarith only [I.distance,h,mul_pos hb (add_pos hb (sub_pos.mpr B.uv))]

theorem large :
    (B.y - B.v) + 2 * B.v * (1 - I.ζ) < I.gain B.v * (I.Ω - B.v) := by
  linarith only [I.paid,I.payment,mul_nonneg B.upos.le (sub_nonneg.mpr I.z1)]

theorem baseline : I.ζ < I.gain B.v := by
  rw [gain,lt_div_iff₀ B.vpos]
  linarith only [mul_pos I.zp I.rp]

end Interp

end
end SPR.N9.Spur

