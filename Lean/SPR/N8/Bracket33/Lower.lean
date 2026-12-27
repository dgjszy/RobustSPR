import SPR.N8.Bracket33.Odd
import SPR.N8.Bracket33.Compare

/-!
# Lowering the seventh product to the true terminal root
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

/-- The factor in (331) before the displacement D/P. -/
def base := (R.n + R.s) / R.δ * (R.n / (R.n + R.m - R.s)) * (R.E / R.z)

def priceY := R.b R.y * ((R.y - R.A) / (R.y - R.k)) * ((R.δ - R.y) / (R.p - R.y))

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Ep : 0 < R.E := sub_pos.mpr (H.v1.trans H.n1)
theorem yp' : R.y < R.p := H.yj.trans H.jp
theorem yq : R.y < R.q := H.yδ.trans H.dq

theorem base_pos : 0 < R.base :=
  mul_pos (mul_pos (div_pos (add_pos H.np H.sp) H.δp)
    (div_pos H.np H.nm)) (div_pos H.Ep H.zp)

theorem priceY_pos : 0 < R.priceY :=
  mul_pos (mul_pos (H.bpos H.yp) (div_pos (sub_pos.mpr H.Ay) (sub_pos.mpr H.ky)))
    (div_pos (sub_pos.mpr H.yδ) (sub_pos.mpr H.yp'))

theorem lower_fraction :
    R.n / (R.n + R.m - R.s) < R.y / (R.y + R.m - R.s) := by
  rw [div_lt_div_iff₀ H.nm H.ym]
  linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr H.sm)]

theorem lower_pole :
    R.g * (R.E / R.z) < (R.y - R.h) * ((R.y - 1 + R.m) / (R.y - 1)) := by
  have hy := sub_pos.mpr H.y1
  have hz := H.zp
  have h : R.E = R.z + R.m := by unfold Frame.E Frame.z Frame.m; ring
  rw [h]
  field_simp
  have h₁ := mul_pos (sub_pos.mpr H.ny)
    (add_pos (mul_pos hz hy) (mul_pos H.mp (sub_pos.mpr H.h1)))
  unfold Frame.g Frame.z at *
  linarith only [h₁]

theorem lower_last :
    R.D / R.P < (R.δ - R.y) / (R.p - R.y) := by
  rw [div_lt_div_iff₀ H.Pp (sub_pos.mpr H.yp')]
  unfold Frame.D Frame.P
  linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr H.pδ)]

theorem lower_y : R.g * R.base * (R.D / R.P) < (R.y - R.h) * R.priceY := by
  have hn := div_pos (add_pos H.np H.sp) H.δp
  have h₁ := mul_lt_mul_of_pos (mul_lt_mul_of_pos_left H.lower_fraction hn)
    H.lower_pole (mul_pos hn (div_pos H.np H.nm))
    ((mul_pos H.gp (div_pos H.Ep H.zp)).trans H.lower_pole)
  have h₂ := mul_lt_mul_of_pos_left H.seventh_gain (sub_pos.mpr H.hy)
  have h₃ : R.g * R.base < (R.y - R.h) * (R.b R.y * ((R.y - R.A) / (R.y - R.k))) := by
    unfold Frame.base
    linarith only [h₁, h₂]
  rw [Frame.priceY, ← mul_assoc]
  exact mul_lt_mul_of_pos h₃ H.lower_last (mul_pos H.gp H.base_pos)
    (div_pos (sub_pos.mpr H.yδ) (sub_pos.mpr H.yp'))

end Valid

end
end SPR.N8.Tail33
