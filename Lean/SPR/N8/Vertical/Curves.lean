import SPR.N8.Vertical.Mapped
import SPR.N8.Horizontal.Curves

/-!
# Pole derivatives of the two residual factors
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section


open Horizontal (Frame Jet)

namespace Residual

variable {F : Frame} (C : Residual F)

theorem value_head :
    Jet (C.value 1) 1 (2 * (F.s * C.m + F.s * C.n - F.u * F.k - F.v * F.k)) := by
  have ht := (((Jet.minus (F.u*F.k)).square.mul (Jet.minus (F.v*F.k)).square).mul
    (Jet.leading C.m C.e F.s)).mul (Jet.leading C.n C.g F.s)
  convert! ht using 1 <;> ring

theorem value_tail :
    Jet (fun x => C.value x 1) ((F.s * (F.u * F.v * F.k ^ 2 * C.e * C.N)) ^ 2)
      (2 * (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) -
        1 / (F.u * F.k) - 1 / (F.v * F.k))) := by
  have ht := (((Jet.sub (mul_pos F.up F.kp).ne').square.mul
    (Jet.sub (mul_pos F.vp F.kp).ne').square).mul
    (Jet.trailing (m := C.m) C.ep F.sp)).mul (Jet.trailing (m := C.n) C.gp F.sp)
  unfold N
  convert! ht using 1 <;> ring

end Residual

end
end SPR.N8.Vertical

