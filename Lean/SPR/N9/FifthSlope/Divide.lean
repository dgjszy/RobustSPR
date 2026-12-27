import SPR.N9.OddTransfer.Charge

/-!
# Dividing the first three lower roots by the first two upper ones

The linear part of the quotient has slope one. Both the value and the
derivative of its remainder have strict signs from the same width budget.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

def denom := F.v * (F.v - D.η)
def numer := (F.v - F.ε) * (F.v - F.ξ) * (F.v - F.u)
def oddResidue := (F.u - D.η) * F.lost + F.ε * F.ξ
def oddConstant := -F.ε * F.ξ * F.u

theorem oddResidue_pos (b : F.Budget) : 0 < F.oddResidue := by
  have hb := b.shift
  unfold oddResidue lost at *
  linarith only [hb]

theorem constant_pos : 0 < F.oddConstant :=
  mul_pos (mul_pos (neg_pos.mpr F.e0) ((D.αp.trans D.ατ).trans (D.τη.trans F.ex)))
    ((D.αp.trans D.ατ).trans (D.τi.trans F.iu))

theorem denom_pos : 0 < F.denom := mul_pos F.vp (sub_pos.mpr F.ev)

theorem numer_pos : 0 < F.numer :=
  mul_pos (mul_pos (sub_pos.mpr (F.e0.trans F.vp)) (sub_pos.mpr F.ξv)) (sub_pos.mpr F.uv)

theorem division :
    F.numer = (F.v - F.u - F.lost) * F.denom + F.oddResidue * F.v + F.oddConstant := by
  unfold numer denom oddResidue oddConstant lost
  ring

theorem divider (b : F.Budget) :
    (F.v - D.τ) * (F.denom / F.numer) - 1 <
      F.oddDistance * (F.denom / F.numer) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_sub_one F.numer_pos.ne',
    div_lt_div_iff_of_pos_right F.numer_pos]
  unfold oddDistance
  linarith only [F.division, mul_pos (F.oddResidue_pos b) F.vp, F.constant_pos]

def logSlope := 1 / (F.v - F.ε) + 1 / (F.v - F.ξ) + 1 / (F.v - F.u) -
  1 / F.v - 1 / (F.v - D.η)

theorem log_identity :
    F.numer * F.denom * F.logSlope =
      F.denom ^ 2 - F.oddResidue * F.v ^ 2 - F.oddConstant * (2 * F.v - D.η) := by
  have he := sub_pos.mpr (F.e0.trans F.vp)
  have hx := sub_pos.mpr F.ξv
  have hu := sub_pos.mpr F.uv
  have hv := F.vp
  have hh := sub_pos.mpr F.ev
  unfold numer denom logSlope oddResidue oddConstant lost
  field_simp
  ring

theorem slope_bound (b : F.Budget) : F.logSlope < F.denom / F.numer := by
  rw [lt_div_iff₀ F.numer_pos]
  apply lt_of_mul_lt_mul_left _ F.denom_pos.le
  have he : 0 < 2 * F.v - D.η := by linarith only [F.vp, F.ev]
  linarith only [F.log_identity, mul_pos (F.oddResidue_pos b) (pow_pos F.vp 2),
    mul_pos F.constant_pos he]

end
end SPR.N9.Twelve.Frame.Fifth
