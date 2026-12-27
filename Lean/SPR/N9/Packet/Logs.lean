import SPR.N9.Short.Early
import SPR.N8.Twin.Ratios

/-!
# Distances and logarithmic increments at the same pair of marks
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio SPR.N8

noncomputable section

open SPR.General.RadiusBound


theorem chord_exp {x y z : ℝ} (hx : x ≠ z) (hy : y ≠ z) :
    Chord.dist x y z = Real.exp (step x y z) := by
  rw [step,changeLog,Real.exp_sub,← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr hy)),
    ← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr hx)),Chord.dist]

theorem ratio_exp {x y : ℝ} {p : ℝ[X]} (hx : 0 < p.eval x) (hy : 0 < p.eval y) :
    Chord.ratio x y p = Real.exp (growth x y p) := by
  rw [growth,changeLog,Real.exp_sub,Real.exp_log hy,Real.exp_log hx,Chord.ratio,
    abs_of_pos hx,abs_of_pos hy]

theorem gain_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y/x = Real.exp (step x y 0) := by
  rw [step,changeLog,sub_zero,sub_zero,Real.exp_sub,Real.exp_log hy,Real.exp_log hx]

variable (L : Layout 3)

theorem lower : Twin.Lower L.Q L.a L.b L.u L.v L.r L.γ L.j := by
  have hw := change_nonneg (L.valid.pos true _ L.low.pos)
    (L.valid.width_mono true L.low.pos L.ab.le)
  have hp : 0 < L.W.eval L.a := L.valid.pos true _ L.low.pos
  have hq : 0 < L.W.eval L.b := L.valid.pos true _ L.high.pos
  have he : growth L.a L.b L.Q =
      step L.a L.b 0 + growth L.a L.b (L.D.P true) + growth L.a L.b L.W := by
    rw [growth,L.at_one L.low,L.at_one L.high,step,sub_zero,sub_zero,
      change_mul (mul_pos L.low.pos (L.low.sign true)).ne'
        (mul_pos L.high.pos (L.high.sign true)).ne' hp.ne' hq.ne',
      change_mul L.low.pos.ne' L.high.pos.ne' (L.low.sign true).ne (L.high.sign true).ne]
    rfl
  have hg := L.bc.trans L.cγ
  have hj := L.bc.trans L.cj
  dsimp only [Twin.Lower]
  rw [chord_exp L.ra.ne' (L.ra.trans L.ab).ne',
    chord_exp (L.ab.trans L.bu).ne L.bu.ne,chord_exp (L.ab.trans L.bv).ne L.bv.ne,
    chord_exp (L.ab.trans hg).ne hg.ne,chord_exp (L.ab.trans hj).ne hj.ne,
    ratio_exp (L.one_pos L.low) (L.one_pos L.high)]
  simp only [← Real.exp_add,Real.exp_le_exp]
  change 0 ≤ growth L.a L.b L.W at hw
  linarith only [he,hw,L.first_log]

end
end SPR.N9.Short.Layout

