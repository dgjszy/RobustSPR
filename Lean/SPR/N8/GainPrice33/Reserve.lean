import SPR.N8.GainPrice33.Upper

/-!
# Keeping the last even gap in both early observations
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def Ω := R.O - R.δ
def frac := R.δ / R.O
def unused := R.Ω / R.O
def V₀ := 1 - R.m * R.unused / (R.C + R.m)
def b₀ := min (R.n / R.δ) (1 / (1 + R.D * (R.z + R.H)))

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Ωpos : 0 < R.Ω := sub_pos.mpr H.dO
theorem frac_pos : 0 < R.frac := div_pos H.δp H.Op
theorem unused_pos : 0 < R.unused := div_pos H.Ωpos H.Op
theorem unused_lt : R.unused < 1 := (div_lt_one H.Op).mpr (sub_lt_self _ H.δp)

theorem V₀_lt : R.V₀ < 1 :=
  sub_lt_self _ (div_pos (mul_pos H.mp H.unused_pos) (add_pos H.Cp H.mp))

theorem V₀_pos : 0 < R.V₀ := by
  rw [Frame.V₀, sub_pos, div_lt_one (add_pos H.Cp H.mp)]
  exact (mul_lt_of_lt_one_right H.mp H.unused_lt).trans (lt_add_of_pos_left _ H.Cp)

theorem b₀_pos : 0 < R.b₀ :=
  lt_min (div_pos H.np H.δp)
    (one_div_pos.mpr (add_pos one_pos (mul_pos H.Dp (add_pos H.zp H.Hp))))

theorem reserve :
    1 + R.v * R.unused / (R.C + R.m) < R.N / R.O * ((R.O - R.v) / (R.N - R.v)) := by
  have ho := H.Op
  have hn := sub_pos.mpr H.vN
  have hv := sub_pos.mpr (H.vN.trans H.Nd)
  rw [show R.C + R.m = R.δ - R.v by unfold Frame.C Frame.m; ring,
    Frame.unused, Frame.Ω]
  field_simp
  linarith only [mul_pos H.vp (mul_pos (sub_pos.mpr H.vO) (sub_pos.mpr H.Nd))]

theorem reserve_v (hv : 1 ≤ R.χ R.v) : R.M R.v ≤ R.V₀ := by
  have hx : 1 < (R.v - R.i) / (R.v - R.A) :=
    (one_lt_div (sub_pos.mpr H.Av)).mpr (sub_lt_sub_left H.iA _)
  have h₁ := hx.trans_le (le_mul_of_one_le_left (one_pos.trans hx).le hv)
  have h₂ := lt_mul_of_one_lt_left (sub_pos.mpr H.vY) h₁
  have h₃ := mul_lt_mul_of_pos_right h₂ (div_pos (sub_pos.mpr H.vO) (sub_pos.mpr H.vN))
  rw [← H.atV] at h₃
  have h₄ := mul_lt_mul_of_pos_left h₃ (div_pos H.Np H.Op)
  rw [← H.difference H.vh.ne' H.vl, mul_left_comm] at h₄
  have h₅ : R.m < R.Y - R.v := sub_lt_sub_right H.Y1 _
  have h₆ := mul_le_mul_of_nonneg_right h₅.le (div_pos
    (mul_pos H.vp H.unused_pos) (add_pos H.Cp H.mp)).le
  have h₇ := mul_lt_mul_of_pos_left H.reserve (sub_pos.mpr H.vY)
  rw [Frame.V₀]
  apply le_of_mul_le_mul_left _ H.vp
  simp only [div_eq_mul_inv] at h₄ h₆ h₇ ⊢
  linarith only [h₄, h₆, h₇]

end Valid

end
end SPR.N8.Tail33
