import SPR.N8.Tilt11.LargeU
import SPR.N8.Tilt11.Sextic

/-!
# The bound for a small normalized first gap
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem even_rate (hc : R.C ≤ 4 / 5) :
    R.κ / 2 ≤ R.C * (2 * R.U₀ / (9 + 4 * R.U₀)) := by
  have hp := D.H.Upos
  have hC := D.H.Cp
  rw [Frame.κ, ← R.n_eq, ← D.H.C_U]
  field_simp
  linarith only [hc]

theorem odd_rate (hc : R.C ≤ 4 / 5) :
    R.D * (R.n - R.i) ≤ R.C * ((1 + 4 * R.U₀ / 5) * (1 - R.U₀) * ((R.n - R.i) / R.n)) := by
  have hC := D.H.Cp
  have hn := D.H.np
  have he := sub_pos.mpr D.gap_pos
  have hh : R.n ≤ 1 + 4 * R.U₀ / 5 := by
    have hg := mul_le_mul_of_nonneg_right hc D.H.Upos.le
    rw [D.H.C_U] at hg
    linarith only [hg, R.n_eq]
  rw [D_eq, ← D.H.C_U]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr D.H.U1).le]

theorem short_share (hc : R.C ≤ 4 / 5) : D.M * D.L ≤ R.C / 7 := by
  rcases le_total R.U₀ (3 / 4) with hu|hu
  · let b := (1 + 4 * R.U₀ / 5) * (1 - R.U₀) * ((R.n - R.i) / R.n) + 2 * R.U₀ / (9 + 4 * R.U₀)
    have hb : D.M ≤ R.C * b := by
      unfold b
      linarith only [D.M_D, D.odd_rate hc, D.even_rate hc]
    have hf : b * (1 - 2 * ((R.n - R.i) / R.n)) ≤ 1 / 7 := parabola D.H.Upos hu
    linarith only [mul_lt_mul_of_pos_left D.L_small D.mp,
      mul_le_mul_of_nonneg_right hb (D.Lp.trans D.L_small).le,
      mul_le_mul_of_nonneg_left hf D.H.Cp.le]
  · linarith only [mul_le_mul_of_nonneg_right D.M_D D.Lp.le,
      D.even_share, D.odd_share hc hu, D.H.Cp]

end Tilt

end
end SPR.N8.Tail33
