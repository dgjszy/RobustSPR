import SPR.N8.High33.Frame

/-!
# Putting the actual angle into the polynomial comparison
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def e₁ := R.C * (R.n + R.C) + R.n * R.z
def J₁ := (R.n + R.C) * (R.C + R.w)
def X₁ := R.C * (R.C + R.H) * (1 + R.C + R.H)
def Y₁ := R.C + R.w * R.H
def T₁ := 2 * R.J₁ + ((R.z + R.H) * (2 * min R.D (1 / 2)) * (R.n + R.C) + 2 * R.z * R.C) * R.w
def E₁ := R.Y₁ * R.e₁ * R.J₁ +
    R.w * (R.B * R.e₁ * (R.J₁ + R.C * R.z * R.w) + R.H * R.e₁ * R.C * R.z * R.w)
def area := R.X₁ * R.e₁ ^ 2 * R.Y₁ * R.J₁ ^ 2

end Frame

namespace Valid

open Frame AngularTables33

variable {R : Frame} (H : Valid R)
include H

theorem e₁_pos : 0 < R.e₁ :=
  add_pos (mul_pos H.Cp (add_pos H.np H.Cp)) (mul_pos H.np H.zp)

theorem J₁_pos : 0 < R.J₁ := mul_pos (add_pos H.np H.Cp) (add_pos H.Cp H.wp)
theorem X₁_pos : 0 < R.X₁ :=
  mul_pos (mul_pos H.Cp (add_pos H.Cp H.Hp)) (add_pos (add_pos one_pos H.Cp) H.Hp)
theorem Y₁_pos : 0 < R.Y₁ := add_pos H.Cp (mul_pos H.wp H.Hp)
theorem area_pos : 0 < R.area :=
  mul_pos (mul_pos (mul_pos H.X₁_pos (sq_pos_of_pos H.e₁_pos)) H.Y₁_pos)
    (sq_pos_of_pos H.J₁_pos)

theorem paid_e : R.z * R.C * (R.n + R.C) * (R.B / R.B₀) = R.B * R.e₁ := by
  have he := H.e₁_pos
  have hz := H.zp
  have hn := H.np
  have hc := H.Cp
  change R.z * R.C * (R.n + R.C) * (R.B / (R.z * R.C * (R.n + R.C) / R.e₁)) = _
  field_simp

theorem raw_fee (hc : R.C ≤ 1) :
    0 ≤ expression R.z R.C R.H R.w (2 * min R.D (1 / 2)) R.e₁ (R.B * R.e₁) := by
  have hd : R.D < 1 := by linarith only [show R.z + R.D = R.C from R.gain_C, hc, H.zp]
  have hp := sub_pos.mpr hd
  have hu : R.z / (1 - R.D) ≤ 1 := (div_le_one hp).mpr
    (by linarith only [show R.z + R.D = R.C from R.gain_C, hc])
  have ht := (div_le_one H.B₀pos).mpr H.B_max
  have he := raw_closed H.Dp hd (div_pos H.zp hp) hu H.Hp H.H_lt H.wp H.w1
    (div_pos H.Bp H.B₀pos).le ht
  simp only [raw, mul_div_cancel₀ _ hp.ne',
    show R.z + R.D = R.C from R.gain_C, R.n_eq, H.paid_e] at he
  exact he

theorem paid_test (hc : R.C ≤ 1) :
    (1 + R.w) * R.X₁ * R.T₁ * R.e₁ * R.E₁ ≤
      (R.ℓ + R.extra) * (R.X₁ * R.e₁ ^ 2 + (R.H * R.e₁ + R.B * R.e₁) * (R.B * R.e₁)) *
        R.Y₁ * R.J₁ ^ 2 := by
  have he := H.raw_fee hc
  simp only [expression, R.n_eq] at he
  rw [show R.ℓ + R.extra = 2 + 4 * R.w + R.w ^ 2 by unfold ℓ extra;ring]
  exact sub_nonneg.mp he

end Valid

end
end SPR.N8.Tail33
