import SPR.N9.FreeInterior.Fifth
import SPR.N9.FreeInterior.Middle

/-!
# Exact costs of the two interior contacts after the same normalization
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem x_section :
    C.oddFactor C.x * (C.x - C.α) = C.xPrice C.x * C.φ C.q * C.Φ C.x := by
  have hx := C.vpos.trans C.vx
  have hf := C.φ_pos C.vq.le
  rw [xPrice,div_mul_cancel₀ _ hf.ne',firstRatio]
  field_simp
  linarith only [congrArg (fun a : ℝ => a * (C.x - C.α)) (C.section_factor C.vx.le)]

theorem y_section :
    C.oddFactor C.y * (C.y - C.ρ) * (C.y - C.π) =
      C.relRate C.y * C.φ C.q * C.Φ C.y * (C.y - C.K) := by
  have hy := C.vpos.trans C.vy
  have hf := C.φ_pos C.vq.le
  have hk := sub_pos.mpr (C.Kv.trans C.vy)
  rw [relRate,div_mul_cancel₀ _ hf.ne',φ]
  field_simp
  linarith only [congrArg (fun a : ℝ => a * ((C.y - C.ρ) * (C.y - C.π))) (C.section_factor C.vy.le)]

theorem sixth_value :
    -C.endZ C.x * (C.k - C.x) * (C.n - C.x) =
      C.xPrice C.x * C.fifthScale * C.Φ C.x * (C.x - C.i) * (C.Y - C.x)*
        (C.h - C.x) * C.lastRatio C.x * C.evenTail C.x := by
  have hh := C.sixth_raw
  rw [C.x_section] at hh
  have hf := C.φ_pos C.vq.le
  have hl := sub_pos.mpr C.ql
  rw [endZ,C.section_eq,lastRatio]
  field_simp
  linarith only [congrArg (fun a : ℝ => C.fifthScale * a) hh]

theorem seventh_value :
    -C.endZ C.y * (C.y - C.k) * (C.y - C.n) =
      C.relRate C.y * C.fifthScale * C.Φ C.y * (C.y - C.K) * (C.y - C.h)*
        (C.y - C.γ) * (C.δ - C.y) * C.lastRatio C.y := by
  have hh := C.seventh_raw
  rw [C.y_section] at hh
  have hf := C.φ_pos C.vq.le
  have hl := sub_pos.mpr C.ql
  rw [endZ,C.section_eq,lastRatio]
  field_simp
  linarith only [congrArg (fun a : ℝ => C.fifthScale * a) hh]


end SPR.N9.FreePin.Layout
end
