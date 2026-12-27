import SPR.N9.FreeInterior.Roots
import SPR.N9.FreeChord.Terminal

/-!
# Both interior contacts read the same odd factor
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def sectionZ (t : ℝ) := C.lo * C.lead false true / (C.hi * C.lead true true) * (t - C.d) * (t - C.j)
def oddFactor (t : ℝ) := (t - C.r) * (t - C.s) / ((t - C.c) * (t - C.ω) * (t - C.η))

theorem section_eq (t : ℝ) : C.rawZ t = C.fifthScale * C.sectionZ t := by
  have := C.lead_pos false true
  have := C.lead_pos true true
  have := C.hp
  unfold rawZ highRate fifthScale sectionZ
  field_simp

theorem section_factor {t : ℝ} (ht : C.v ≤ t) :
    C.oddFactor t * t = C.upperShape t * C.Φ t := by
  have := sub_pos.mpr (C.ξv.trans_le ht)
  unfold oddFactor upperShape Φ
  field_simp

theorem sixth_raw :
    -C.sectionZ C.x * (C.k - C.x) * (C.n - C.x) =
      C.oddFactor C.x * (C.x - C.α) * (C.x - C.i) * (C.Y - C.x) * (C.h - C.x) * (C.l - C.x) * C.evenTail C.x := by
  have hh : (C.sheet true false).eval C.x = 0 := by
    rw [sheet,taylor_eval,x,sub_add_cancel]
    exact C.five.zero _ _ (by decide) (by decide)
  rw [C.corner,eval_add,eval_mul,eval_mul,C.toFrame.low,C.Hminus,
    C.toFrame.high,C.partF] at hh
  have := C.hp
  have := C.lead_pos true true
  have := sub_pos.mpr (C.cv.trans C.vx)
  have := sub_pos.mpr (C.ω_v.trans C.vx)
  have := sub_pos.mpr (C.η_v.trans C.vx)
  unfold sectionZ oddFactor evenTail evenScale
  field_simp
  linear_combination -hh

theorem seventh_raw :
    -C.sectionZ C.y * (C.y - C.k) * (C.y - C.n) =
      C.oddFactor C.y * (C.y - C.ρ) * (C.y - C.π) * (C.y - C.h) * (C.y - C.γ) * (C.δ - C.y) * (C.l - C.y) := by
  have hh : (C.sheet true true).eval C.y = 0 := by
    rw [sheet,taylor_eval,y,sub_add_cancel]
    exact C.six.zero _ _ (by decide) (by decide)
  rw [C.corner,eval_add,eval_mul,eval_mul,C.toFrame.low,C.Hminus,
    C.toFrame.high,C.Fplus] at hh
  have := C.hp
  have := C.lead_pos true true
  have := sub_pos.mpr (C.cv.trans C.vy)
  have := sub_pos.mpr (C.ω_v.trans C.vy)
  have := sub_pos.mpr (C.η_v.trans C.vy)
  unfold sectionZ oddFactor
  field_simp
  linear_combination -hh


end SPR.N9.FreePin.Layout
end
