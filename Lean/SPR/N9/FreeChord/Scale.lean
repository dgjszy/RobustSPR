import SPR.N9.FreeChord.Terminal

/-!
# Reversal of the quadratic keeping the same positive scale
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord

def chordGain := C.backPt C.h * C.highRate / ((C.l - C.q) * C.φ C.q)
def measureZ (t : ℝ) := FreeChord.direct C.chordGain (C.normPt C.d) (C.normPt C.j) (C.normPt t)
def scaleZ := C.backPt C.h / C.lateUnit ^ 2

theorem scaleZ_pos : 0 < C.scaleZ :=
  div_pos (C.backPt_pos C.vh) (sq_pos_of_pos C.lateUnit_pos)

theorem measure_eq (t : ℝ) : C.measureZ t = C.scaleZ * C.endZ t := by
  have he := C.lateUnit_pos
  have := sub_pos.mpr C.ql
  have := C.φ_pos C.vq.le
  unfold measureZ scaleZ FreeChord.direct normPt chordGain endZ rawZ
  field_simp
  ring

theorem rev_base {t : ℝ} (ht : C.v < t) :
    C.backPt t ^ 2 * (C.scaleZ * C.endBase t) = C.chord.weight (C.backPt t) * C.relRate t := by
  have hu := C.lateUnit_pos
  have hh := sub_pos.mpr C.vh
  have hw := sub_pos.mpr ht
  change _ = (C.backPt C.h - C.backPt t) * (1 - C.normPt C.γ * C.backPt t)*_
  unfold scaleZ endBase backPt normPt
  field_simp
  ring

theorem rev_read {t : ℝ} (ht : C.v < t) :
    rev C.chordGain (C.normPt C.d) (C.normPt C.j) (C.backPt t) =
      C.backPt t ^ 2 * (C.scaleZ * C.endZ t) := by
  rw [rev_eq (C.backPt_inv ht),← C.measure_eq]
  rfl

theorem eighth_rev :
    C.chord.weight C.chord.S * (1 - C.chord.d * (C.chord.S - C.chord.T)) <
      rev C.chordGain (C.normPt C.d) (C.normPt C.j) C.chord.S := by
  change C.chord.weight (C.backPt C.p) * (1 - C.priceSlope * (C.backPt C.p - C.backPt C.q)) <
    rev _ _ _ (C.backPt C.p)
  rw [C.slope_eq,← C.rev_base C.vp,C.rev_read C.vp]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left C.eighth_Z C.scaleZ_pos)
    (sq_pos_of_pos (C.backPt_pos C.vp))

theorem ninth_rev :
    rev C.chordGain (C.normPt C.d) (C.normPt C.j) C.chord.T < C.chord.weight C.chord.T := by
  have hr : C.relRate C.q = 1 := div_self (C.φ_pos C.vq.le).ne'
  change rev _ _ _ (C.backPt C.q) < C.chord.weight (C.backPt C.q)
  rw [C.rev_read C.vq]
  have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left C.ninth_Z C.scaleZ_pos)
    (sq_pos_of_pos (C.backPt_pos C.vq))
  rwa [C.rev_base C.vq,hr,mul_one] at h


end SPR.N9.FreePin.Layout
end
