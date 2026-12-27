import SPR.N9.FifthGain.Pole
import SPR.N9.Chord9.Physical

/-!
# Bounds from the opposite secant and the increasing high factor

The upper bound on h uses an actual minimizing reciprocal row. The
lower bound on the early price uses the corresponding inverse maximum.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem spread : h M < l M + I M := by
  obtain ⟨q⟩ := Secant.exists_peak M
  have hh := Chord9.roots q
  change h M / z M + (1 - h M / z M * Secant.y M) * Chord9.joint q <
    l M / z M + I M / z M - l M / z M * (I M / z M) * Secant.y M at hh
  have hz : 0 < z M := (E M).ip
  have h₁ : 0 < 1 - h M / z M * Secant.y M := sub_pos.mpr (Secant.domain M _)
  have h₂ := mul_pos h₁ (Chord9.joint_pos q)
  have h₃ : 0 < l M / z M * (I M / z M) * Secant.y M :=
    mul_pos (mul_pos (div_pos (hz.trans (zl M)) hz)
      (div_pos (hz.trans (zI M)) hz)) (Secant.pp M _)
  have ht : h M / z M < l M / z M + I M / z M := by linarith only [hh,h₂,h₃]
  rw [← add_div] at ht
  exact (div_lt_div_iff_of_pos_right hz).mp ht

theorem early_floor : z M - P M < fee M (b M) * z M := by
  have hz := sub_pos.mpr (E M).si
  have hc := sub_pos.mpr ((cP M).trans (E M).si)
  have hu := mul_lt_mul_of_pos_right (fee_gt M (b_pos M).le (bz M)) (E M).ip
  have hl := mul_lt_mul_of_pos_right (sub_lt_sub_left (rc M) (z M)) hz
  have hi := fixed M
  apply lt_of_mul_lt_mul_right _ hc.le
  change inverseMax M * z M < fee M (b M) * z M at hu
  change (z M - c M) * (z M - P M) < (z M - r M) * (z M - P M) at hl
  linarith only [hl,hi,mul_lt_mul_of_pos_right hu hc]

theorem gap_low (ht : lifted M) : z M * (s M - P M) < c M * (z M - P M) := by
  have hh := low_lock M (implies_rise M ht)
  have hz := sub_pos.mpr (sz M)
  have hc := sub_pos.mpr ((cP M).trans (E M).si)
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  have he : e M < P M := eP M
  have hp : 0 < z M - c M := hc
  linarith only [hh,mul_pos hr hz,mul_pos hp (sub_pos.mpr he)]

theorem gap_small (ht : lifted M) : s M - c M < P M := by
  have hz : 0 < z M := (E M).ip
  have hc := (b_pos M).trans (bc M)
  apply lt_of_mul_lt_mul_left _ hz.le
  linarith only [gap_low M ht,mul_pos hc (P_pos M)]

theorem high_bound :
    (h M - b M) * (z M - b M) * (z M - b M) <
      2 * z M * (l M - b M) * (I M - b M) := by
  have hp := (b_pos M).trans (bz M)
  have hb := sub_pos.mpr (bz M)
  have h₁ := sub_pos.mpr (zl M)
  have h₂ := sub_pos.mpr (zI M)
  have h₃ := (sub_lt_self (h M) (b_pos M)).trans (spread M)
  have h₄ := mul_pos (mul_pos hp h₁) (sub_pos.mpr ((bz M).trans (zI M)))
  have h₅ := mul_pos (mul_pos hp h₂) (sub_pos.mpr ((bz M).trans (zl M)))
  have h₆ := mul_pos (mul_pos (b_pos M) hb) (add_pos h₁ h₂)
  linarith only [mul_lt_mul_of_pos_right h₃ (mul_pos hb hb),h₄,h₅,h₆]

end SPR.N9.FifthGain
end
