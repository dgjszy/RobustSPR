import SPR.N8.Horizontal.Curves
import SPR.N8.Horizontal.Readings

/-!
# Converting the first-order charge to a tangent constraint
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Residual

variable {F : Frame} (C : Residual F)


def diff := 1/(F.s*F.A)+1/(F.s*F.B)+1/F.f+1/F.h-
  (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) - 1 / (F.u * F.k) - 1 / (F.v * F.k))

theorem first_bound :
    1 / F.B + F.s / (F.u * F.k) + F.s / (F.v * F.k) - F.s / C.N ≤ F.s * C.diff := by
  have h_0 := F.sp
  have h_1 := F.AP
  have h_2 := F.bp
  have h_3 := F.fp
  have h_4 := F.hp
  have h_5 := F.kp
  have h_6 := F.up
  have h_7 := F.vp
  have he := C.ep
  have hg := C.gp
  have ha : C.m/(C.e^2*F.s) ≤ 1/(F.s*F.A) := by
    field_simp
    linarith only [C.inv]
  have hb : C.n/(C.g^2*F.s) ≤ 1/C.N := by
    unfold N
    field_simp
    linarith only [mul_le_mul_of_nonneg_left C.ng he.le,mul_le_of_le_one_left hg.le C.et]
  have hf := one_div_pos.mpr F.fp
  have hh := one_div_pos.mpr F.hp
  have hi : F.s*(1/(F.s*F.B)) = 1/F.B := by field_simp
  unfold diff
  simp only [div_eq_mul_inv] at *
  linarith only [hi,mul_le_mul_of_nonneg_left ha F.sp.le,
    mul_le_mul_of_nonneg_left hb F.sp.le,mul_pos F.sp hf,mul_pos F.sp hh]

theorem boundary (hb :
    2 * (F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2 * C.diff ≤
      2 * (F.f + F.h + F.k * (1 + F.u * F.v)) * F.h * F.s ^ 5) :
    F.tangent C.N ≤ F.debit := by
  have hs := F.sp
  have hf := F.fp
  have hh := F.hp
  have hl := mul_le_mul_of_nonneg_left C.first_bound (sq_nonneg (F.A*F.B))
  refine le_trans hl ?_
  unfold Frame.debit
  apply le_of_mul_le_mul_left _ (show 0 < 2*F.s^3*(F.f*F.h)^2 by positivity)
  rw [mul_assoc (2*F.s^3) _ (_/_),mul_div_cancel₀ _ (by positivity)]
  convert hb using 1 <;> ring

end Residual

end
end SPR.N8.Horizontal
