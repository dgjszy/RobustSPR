import SPR.N9.Quartet.Remote

/-!
# The positive denominator in the main spectral term
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

def debt (t : ℝ) := 2 * (1 / (L.w - t) - 1 / (I.W - t)) + I.g / (t * (t + I.g))
def slope (t : ℝ) := 1 / (L.l - t) - I.debt t
def factor (t : ℝ) := (L.w - t) ^ 2 * (t + I.g) / ((I.W - t) ^ 2 * t * (L.l - t))
def q := 1 / (I.Z - L.p)
def j := 1 / (I.W - L.p)
def e := 1 / (L.p - I.Ω)
def cost := I.slope L.m / (1 - I.slope L.m)

theorem qp : 0 < I.q := one_div_pos.mpr (sub_pos.mpr I.pZ)
theorem jp : 0 < I.j := one_div_pos.mpr (sub_pos.mpr I.pW)
theorem ep : 0 < I.e := one_div_pos.mpr (sub_pos.mpr I.Ωp)

theorem jq : I.j < I.q :=
  one_div_lt_one_div_of_lt (sub_pos.mpr I.pZ) (sub_lt_sub_right I.ZW L.p)

theorem debt_pos {t : ℝ} (h : 0 < t) (hw : t < L.w) : 0 < I.debt t :=
  add_pos (mul_pos (by norm_num)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr hw) (sub_lt_sub_right I.wW _))))
    (div_pos I.gp (mul_pos h (add_pos h I.gp)))

theorem factor_pos {t : ℝ} (h : 0 < t) (hl : t < L.l) : 0 < I.factor t :=
  div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr (hl.trans L.lw))) (add_pos h I.gp))
    (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr (hl.trans (L.lw.trans I.wW)))) h)
      (sub_pos.mpr hl))

include I in
theorem far : 2 * (L.l - L.v) < L.w - L.v := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨R⟩ := P.roots
  have h₀ := R.bare
  have hj := one_div_lt_one_div_of_lt (sub_pos.mpr (L.vp.trans I.pZ))
    (sub_lt_sub_right I.ZW L.v)
  have hh : 2 / (L.w - L.v) < 1 / (L.l - L.v) := by
    linarith only [R.toll,h₀,hj,I.gpos,div_pos I.gp (mul_pos L.vpos (add_pos L.vpos I.gp))]
  rw [div_lt_div_iff₀ (sub_pos.mpr (L.vp.trans L.pw)) (sub_pos.mpr L.vl),one_mul] at hh
  exact hh

theorem entry : I.g₀ + 1 / (I.W - L.v) + 1 / (I.Z - L.v) < I.slope L.v := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨R⟩ := P.roots
  have hh := R.bare
  rw [show (2:ℝ) / (L.w - L.v) = 2 * (1 / (L.w - L.v)) by ring] at hh
  unfold slope debt
  linarith only [hh,R.toll]

end Plot

end
end SPR.N9.Quartet

