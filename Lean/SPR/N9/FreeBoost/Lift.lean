import SPR.N9.FreeBoost.Retain

/-!
# The same end distance improves the terminal secant
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord
def chordLengthRatio := (C.q - C.v) / (C.l - C.q)
def liftSlope := C.chordLengthRatio * C.relRate C.p / C.chord.S

theorem chordLengthRatio_pos : 0 < C.chordLengthRatio :=
  div_pos (sub_pos.mpr C.vq) (sub_pos.mpr C.ql)
theorem pRate_pos : 0 < C.relRate C.p := div_pos (C.φ_pos C.vp.le) (C.φ_pos C.vq.le)
theorem liftSlope_pos : 0 < C.liftSlope :=
  div_pos (mul_pos C.chordLengthRatio_pos C.pRate_pos) C.chord.sp

theorem lastRatio_eq (t : ℝ) :
    C.lastRatio t = 1 + C.chordLengthRatio * (1 - C.chord.T * C.normPt t) := by
  have := C.lateUnit_pos
  have := sub_pos.mpr C.vq
  have := sub_pos.mpr C.ql
  change _ = 1 + C.chordLengthRatio * (1 - C.backPt C.q * C.normPt t)
  unfold lastRatio chordLengthRatio backPt normPt
  field_simp
  ring

theorem vFactor_eq : C.vFactor = C.payFactor * (1 + C.chordLengthRatio) := by
  rw [vFactor,C.lastRatio_eq,C.normPt_v,mul_zero,sub_zero,mul_one]

theorem kFactor_eq :
    C.kFactor = C.payFactor * (1 + C.chordLengthRatio * (1 - C.chord.T * C.normPt C.k)) := by
  rw [kFactor,C.lastRatio_eq]

theorem lifted_eq :
    1 - (C.chord.d - C.liftSlope) * (C.chord.S - C.chord.T) = C.relRate C.p * C.lastRatio C.p := by
  have he : 1 - C.chord.d * (C.chord.S - C.chord.T) = C.relRate C.p := C.slope_eq
  have hf : C.chord.S * C.normPt C.p = 1 := C.backPt_inv C.vp
  have hh := C.chord.sp
  rw [C.lastRatio_eq,liftSlope]
  field_simp
  linarith only [congrArg (fun t => C.chord.S * t) he,
    congrArg (fun t => C.relRate C.p * C.chordLengthRatio * C.chord.T * t) hf]

def lifted : Chord where
  S := C.chord.S
  T := C.chord.T
  L := C.chord.L
  C := C.chord.C
  d := C.chord.d - C.liftSlope
  tp := C.chord.tp
  ts := C.chord.ts
  so := C.chord.so
  lo := C.chord.lo
  cp := C.chord.cp
  co := C.chord.co
  ratio := by
    rw [C.lifted_eq]
    exact mul_pos C.pRate_pos (one_pos.trans (C.lastRatio_gt C.pq))

theorem lifted_lt : C.lifted.d * C.lifted.S < 1 := by
  change (C.chord.d - C.liftSlope) * C.chord.S < 1
  linarith only [C.priceSlope_lt,mul_pos C.liftSlope_pos C.chord.sp]


end SPR.N9.FreePin.Layout
end
