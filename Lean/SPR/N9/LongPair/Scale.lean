import SPR.N9.LongPair.Build

/-!
# Restoring both upper amplitudes and the sign of the fourth odd factor
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def scale := C.hi*C.focus false*C.focus false*C.focus true

theorem scale_pos : 0 < C.scale :=
  mul_pos (mul_pos (mul_pos C.hp (C.focus_pos _)) (C.focus_pos _)) (C.focus_pos _)

theorem real_F : C.topF = const (C.focus false)*C.pack.evenPart := C.jetF

theorem real_H : C.topH = -(const (C.focus true)*C.pack.oddPart) := by
  have ht : C.stage.tilt (C.W-C.γ) 1 = -C.S C.W := by
    change const (C.W-C.γ)-const 1*C.S C.γ = -C.S C.W
    rw [const_sub,const_one,one_mul]
    unfold S Span.shift
    ring
  change C.topH = -(const (C.focus true) *
    (C.span.X^0 * C.S C.ξ * C.S C.K * C.S C.N * C.stage.tilt (C.W-C.γ) 1))
  rw [ht,pow_zero,one_mul,mul_neg,mul_neg,neg_neg]
  exact C.jetH

theorem determinant :
    C.topF*C.D₀ - C.topH*C.E = const (C.focus false)*const (C.focus true)*C.pack.det := by
  rw [C.real_F,C.real_H]
  have h (b : Bool) : jet C.span (C.width b) =
      const (C.focus b)*jet C.span (C.normWidth b) := by
    rw [C.regular,map_mul,jet_C]
  rw [D₀,E,h,h]
  change _ = _*(C.pack.evenPart*jet C.span (C.normWidth true) +
    C.pack.oddPart*jet C.span (C.normWidth false))
  ring

end Chart

end
end SPR.N9.LongPair
