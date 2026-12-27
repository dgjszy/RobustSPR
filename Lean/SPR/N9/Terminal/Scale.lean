import SPR.N9.Terminal.Build

/-!
# No independent normalization of the four true ends
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

def scale := C.hi*C.focus true*C.focus true*C.focus false
theorem scale_pos : 0 < C.scale :=
  mul_pos (mul_pos (mul_pos C.hp (C.focus_pos _)) (C.focus_pos _)) (C.focus_pos _)

theorem real_F : C.topF = const (C.focus true)*C.pack.evenPart := C.jetF

theorem real_H : C.topH = const (C.focus false)*C.pack.oddPart := by
  have he : C.stage.tilt 1 0 = 1 := by simp [PairJet.Stage.tilt]
  change C.topH = const (C.focus false) *
    (C.B.X^1 * C.S C.ξ * C.S C.K * C.S C.N * C.stage.tilt 1 0)
  rw [he,pow_one,mul_one]
  exact C.jetH

theorem determinant :
    C.topF*C.D₀ + C.topH*C.E = const (C.focus true)*const (C.focus false)*C.pack.det := by
  rw [C.real_F,C.real_H]
  have h (b : Bool) : jet C.B (C.width b) =
      const (C.focus b)*jet C.B (C.normWidth b) := by
    rw [C.regular,map_mul,jet_C]
  rw [D₀,E,h,h]
  change _ = _*(C.pack.evenPart*jet C.B (C.normWidth false) +
    C.pack.oddPart*jet C.B (C.normWidth true))
  ring

end Chart

end
end SPR.N9.Terminal
