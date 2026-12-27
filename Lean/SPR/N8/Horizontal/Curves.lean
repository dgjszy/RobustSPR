import SPR.N8.Horizontal.Residual
import SPR.N8.Horizontal.Jet

/-!
# The quadratic factors and the four pole derivatives
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


namespace Jet

theorem leading (m e s : ℝ) :
    Jet (fun x => quadAt m e 1 (s * x)) 1 (2 * m * s) := by
  have h := hasDerivAt_id' (0:ℝ)
  refine ⟨by simp [quadAt],?_⟩
  unfold quadAt
  convert (((hasDerivAt_const (0:ℝ) ((1:ℝ)^2)).add
    ((h.const_mul s).const_mul (2*m*1))).add (((h.const_mul s).pow 2).const_mul (e^2)))
    using 1
  ring

theorem trailing {m e s : ℝ} (he : 0 < e) (_hs : 0 < s) :
    Jet (fun x => quadAt m e x (s * 1)) (e ^ 2 * s ^ 2) (2 * m / (e ^ 2 * s)) := by
  have h := hasDerivAt_id' (0:ℝ)
  refine ⟨by simp [quadAt],?_⟩
  unfold quadAt
  convert (((h.pow 2).add ((h.const_mul (2*m)).mul_const (s*1))).add_const (e^2*(s*1)^2))
    using 1
  field_simp
  ring

end Jet

namespace Frame

variable (F : Frame)

theorem square_head : Jet (F.square 1) 1 (2 * (F.s * F.A + F.s * F.B + F.f + F.h)) := by
  have ht := (((Jet.head (F.s*F.A)).square.mul (Jet.head (F.s*F.B)).square).mul
    (Jet.head F.f).square).mul (Jet.head F.h).square
  convert! ht using 1 <;> ring

theorem square_tail :
    Jet (fun x => F.square x 1) ((F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2)
      (2 * (1 / (F.s * F.A) + 1 / (F.s * F.B) + 1 / F.f + 1 / F.h)) := by
  have ht := (((Jet.tail (mul_pos F.sp F.AP).ne').square.mul
    (Jet.tail (mul_pos F.sp F.bp).ne').square).mul
    (Jet.tail F.fp.ne').square).mul (Jet.tail F.hp.ne').square
  convert! ht using 1 <;> ring

end Frame

namespace Residual

variable {F : Frame} (C : Residual F)

theorem value_head :
    Jet (C.value 1) 1 (2 * (F.s * C.m + F.s * C.n - F.u * F.k - F.v * F.k)) := by
  have ht := (((Jet.minus (F.u*F.k)).square.mul (Jet.minus (F.v*F.k)).square).mul
    (Jet.leading C.m C.e F.s)).mul (Jet.leading C.n C.g F.s)
  convert! ht using 1 <;> ring

theorem value_tail :
    Jet (fun x => C.value x 1) ((F.s * (F.u * F.v * F.k ^ 2 * C.N)) ^ 2)
      (2 * (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) -
        1 / (F.u * F.k) - 1 / (F.v * F.k))) := by
  have ht := (((Jet.sub (mul_pos F.up F.kp).ne').square.mul
    (Jet.sub (mul_pos F.vp F.kp).ne').square).mul
    (Jet.trailing (m := C.m) C.ep F.sp)).mul (Jet.trailing (m := C.n) C.gp F.sp)
  unfold N
  convert! ht using 1 <;> ring

end Residual

end
end SPR.N8.Horizontal
