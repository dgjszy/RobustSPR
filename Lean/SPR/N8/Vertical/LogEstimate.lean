import SPR.N8.Vertical.Full

/-!
# Paying the logarithmic derivative at the early pole
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame)

def logSpan (F : Frame) (C : Residual F) :=
  1 / (F.s * F.A) + 1 / (F.s * F.B) + 1 / F.f + 1 / F.h-
    (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) - 1 / (F.u * F.k) - 1 / (F.v * F.k))

namespace Data
variable (F : Data)

theorem take (hn : F.C.n ≤ F.C.g) :
    F.slope ≤ F.s * (F.A * F.B) * logSpan F.toFrame F.C := by
  have h_0 := F.sp
  have h_1 := F.AP
  have h_2 := F.bp
  have h_3 := F.fp
  have h_4 := F.hp
  have h_5 := F.C.ep
  have h_6 := F.C.gp
  have h_7 := F.up
  have h_8 := F.vp
  have h_9 := F.kp
  have he : F.C.n/(F.C.g^2*F.s) ≤ 1/F.C.N := by
    unfold Residual.N
    field_simp
    exact hn
  have ha : 1/(F.s*F.A)+1/(F.s*F.B)-
      (F.C.m/(F.C.e^2*F.s)+1/F.C.N-1/(F.u*F.k)-1/(F.v*F.k)) ≤
      logSpan F.toFrame F.C := by
    unfold logSpan
    linarith only [he,one_div_pos.mpr F.fp,one_div_pos.mpr F.hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
  apply le_of_eq
  unfold slope Residual.N
  field_simp
  ring

theorem derivative (hn : F.C.n ≤ F.C.g)
    (he : 2 * (F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2 * logSpan F.toFrame F.C ≤
      2 * F.extent * F.h * F.s ^ 5 * F.O ^ 2) :
    F.A * F.B * F.slope ≤ F.O ^ 2 * F.price := by
  have h_0 := F.sp
  have h_1 := F.AP
  have h_2 := F.bp
  have h_3 := F.fp
  have h_4 := F.hp
  refine (mul_le_mul_of_nonneg_left (F.take hn) (by positivity)).trans ?_
  unfold price
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*F.s^3 by positivity)
  linarith only [he]

end Data

end
end SPR.N8.Vertical
