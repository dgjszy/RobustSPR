import SPR.N8.Slope.Gap

/-!
# The normalized spectral difference at both double zeros
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

def diff (z : ℝ) := F.V z^2*F.R₀ z-F.T z*F.D z

include F in
theorem rp : 0 < B.R B.L B.v :=
  mul_pos (sq_pos_of_pos (sub_pos.mpr B.τv)) F.lp
include F in
theorem sp : 0 < B.S B.L B.v := mul_pos (sq_pos_of_pos (B.Vearly B.vx)) F.rp

theorem identity (z : ℝ) : B.q (F.point z) = B.S B.L B.v * F.diff z := by
  have h := B.odd B.v
  rw [show B.U B.v = 0 by simp [Layout.U],zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  have hd : B.D.eval (F.point z) = B.D.eval B.v*F.D z := F.dp z
  unfold Data.q diff
  rw [F.tShift,hd]
  unfold Layout.S at h ⊢
  rw [F.vShift,F.rShift]
  linear_combination F.T z*F.D z*h

theorem leftDiff : F.diff (-F.h) = 0 := by
  apply mul_left_cancel₀ F.sp.ne'
  rw [← F.identity,F.leftNode,Data.q,B.odd]
  simp [Layout.U]

theorem rightDiff : F.V (1 / F.w) * F.R₀ (1 / F.w) < (1 + 1 / F.w) * F.T (1 / F.w) := by
  have he (z : ℝ) := F.P.one (F.point z)
  have hh := F.P.one B.v
  unfold Interp.A at he hh
  rw [show B.U B.v = 0 by simp [Layout.U],zero_mul] at hh
  change B.V B.v*B.R B.L B.v+B.γ*F.I.ω*(F.ξ*B.T B.v) = 0 at hh
  have hn := he (1/F.w)
  rw [F.vShift,F.rShift,F.node,F.tShift,F.rightNode] at hn
  have hu : 0 < B.U B.l := mul_pos (sub_pos.mpr (B.uv.trans B.vl)) (sub_pos.mpr B.vl)
  apply lt_of_mul_lt_mul_left _ (mul_pos (B.Vearly B.vx) F.rp).le
  have hu' := mul_neg_of_pos_of_neg hu F.P.last
  linarith only [hn,hu',congrArg (fun a : ℝ => a*((1+1/F.w)*F.T (1/F.w))) hh]

end Axis

end
end SPR.N8.Slope
