import SPR.N8.GainPrice33.Scaled
import SPR.N8.AngularTables33.Complete

/-!
# Upper angle hypothesis and the price to recover from the even reserve
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

/-- The bound on the excess gain at q. -/
def M₁ := (R.z + R.H) * min R.D (1 / 2) + R.κ

/-- The four angular comparisons all use the same physical function U. -/
structure Angular : Prop where
  uv : 1 ≤ R.U R.v
  ux : 1 ≤ R.U 1
  uq : 0 < R.U R.q
  ub : R.U R.q ≤ 1 + R.M₁ / R.q
  pp : R.U R.q * R.f R.q ≤ R.U R.p * R.f R.p
  yy : R.U R.q * R.f R.q ≤ R.U R.y * R.f R.y

def ℓ := 2 + 2 * R.w
def extra := R.w * (2 + R.w)
def α := R.ℓ / (R.ℓ + R.extra)
def premium := 1 + R.Ω / (R.C + R.m)
def paidΩ := R.B * (R.H + R.B) / (R.C * (R.C + R.H) * (1 + R.C + R.H))
def factorQ := 1 + (R.B + (R.H + R.B) * R.κ / R.q) / (R.q - R.i)
def coverQ := (1 + R.M₁ / R.q) * R.factorQ

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)
include H

theorem ℓ_pos : 0 < R.ℓ := by have ht := H.wp; unfold Frame.ℓ; positivity
theorem extra_pos : 0 < R.extra := mul_pos H.wp (add_pos (by norm_num) H.wp)
theorem α_pos : 0 < R.α := div_pos H.ℓ_pos (add_pos H.ℓ_pos H.extra_pos)
theorem premium_gt : 1 < R.premium :=
  lt_add_of_pos_right _ (div_pos H.Ωpos (add_pos H.Cp H.mp))
theorem M₁_pos : 0 < R.M₁ :=
  add_pos (mul_pos (add_pos H.zp H.Hp) (lt_min H.Dp (by norm_num))) H.kp'

theorem α_pay (hc : R.C ≤ 1) : 1 ≤ R.α + R.α * R.tA := by
  have hl := H.ℓ_pos
  have he := H.extra_pos
  have hq : 4 * R.extra ≤ 3 * R.ℓ := by
    unfold Frame.extra Frame.ℓ
    linarith only [mul_nonneg (sub_pos.mpr H.w1).le (by
      linarith only [H.wp] : 0 ≤ 6 + 4 * R.w)]
  unfold Frame.α
  field_simp
  linarith only [hq, mul_le_mul_of_nonneg_left (H.tA_bound hc) hl.le, hl]

end Valid

end
end SPR.N8.Tail33
