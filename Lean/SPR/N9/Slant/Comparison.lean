import SPR.N9.Slant.Gap

/-!
# Both contact spectra on the true rescaled line
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


def T₀ (z : ℝ) := (1 + F.C * z) * (1 - F.k * z) * (1 - F.K * z)
def diff (z : ℝ) := F.V z ^ 2 * F.R₀ z - F.T₀ z * F.D z

theorem coreShift (z : ℝ) :
    Spur.core B.toLayout (F.point z) = Spur.core B.toLayout B.v * F.T₀ z := by
  have ha := sub_pos.mpr B.cv
  have hb := sub_pos.mpr B.vd
  have hc := sub_pos.mpr B.vj
  unfold Spur.core point T₀ C k K
  field_simp
  ring

include F in
theorem rp : 0 < B.R B.L B.v :=
  mul_pos (sq_pos_of_pos (sub_pos.mpr B.τv)) F.lp
include F in
theorem sp : 0 < B.S B.L B.v := mul_pos (sq_pos_of_pos (B.Vearly B.vx)) F.rp

theorem identity (z : ℝ) : B.q (F.point z) = B.S B.L B.v * F.diff z := by
  have h := B.odd B.v
  rw [show B.U B.v = 0 by simp [Layout.U],zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  have hd : B.D.eval (F.point z) = B.D.eval B.v * F.D z := F.dp z
  unfold Data.q diff
  rw [F.coreShift,hd]
  unfold Layout.S at h ⊢
  rw [F.vShift,F.rShift]
  linear_combination F.T₀ z * F.D z * h

theorem leftDiff : F.diff (-F.h) = 0 := by
  apply mul_left_cancel₀ F.sp.ne'
  rw [← F.identity,F.leftNode,Data.q,B.odd]
  simp [Layout.U]

theorem rightDiff : F.V (1 / F.w) * F.R₀ (1 / F.w) < (1 + 1 / F.w) * F.T (1 / F.w) := by
  have he (z : ℝ) := F.P.one (F.point z)
  have hh := F.P.one B.v
  unfold Interp.A at he hh
  rw [show B.U B.v = 0 by simp [Layout.U],zero_mul] at hh
  change B.V B.v * B.R B.L B.v + B.γ * F.I.ω * (F.ξ * B.T B.v) = 0 at hh
  have hn := he (1 / F.w)
  rw [F.vShift,F.rShift,F.node,F.tShift,F.rightNode] at hn
  have hu : 0 < B.U B.l := mul_pos (sub_pos.mpr (B.uv.trans B.vl)) (sub_pos.mpr B.vl)
  apply lt_of_mul_lt_mul_left _ (mul_pos (B.Vearly B.vx) F.rp).le
  have hu' := mul_neg_of_pos_of_neg hu F.P.last
  linarith only [hn,hu',congrArg (fun a : ℝ => a * ((1 + 1 / F.w) * F.T (1 / F.w))) hh]


end Axis

end
end SPR.N9.Slant

