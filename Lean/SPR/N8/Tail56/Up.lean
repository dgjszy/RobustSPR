import SPR.N8.Tail56.Extra
import SPR.N8.Five.Velocity
import SPR.N8.Tail56.Decompose
import SPR.N8.Five.Cubic
import SPR.N8.Five.TouchSlope

/-!
# The minimum of the two relative slopes at p
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem increasing : Up B.p (G I false) := by
  have h₁ := B.Rpos (B.lower_pos B.hm B.ml)
  have h₂ := pos_of_mul_pos_right h₁ (sq_nonneg (B.m-B.τ))
  have a := pairGain B.L B.pm' B.mp (χp B) (χ1 B) I.kp h₂ I.radius
  have c := fraction B.xm B.mp I.kp B.τp.le B.τx.le
  unfold G residual
  simpa only [residual,shift,Bool.false_eq_true,if_false,div_one] using
    ((a.up.mul c.up.sq).mul I.mainFactor.up :
      Up B.p (fun z => pairDiv B.L z*frac 0 B.τ z^2*I.M z))

theorem residualPos {C : ℝ → ℝ} (R : Form.Rising C (1 + I.ζ) 0 B.τ I.β I.Ω) :
    0 < J I false C B.p := by
  have hh := ((upConst (inv_pos.mpr I.wp) B.p).mul (I.upC R)).mul I.mainFactor.up
  apply mul_pos hh.1
  simpa [shift] using B.dw.pos B.p B.ppos

theorem rightSlope {v : ℝ} (hv : HasDerivAt (test B false) v B.p) :
    min (2 * B.p / (B.p - I.Ω)) (mean B.D B.p) * test B false B.p ≤ B.p * v := by
  obtain ⟨P⟩ := I.projection
  obtain ⟨C,⟨R⟩,he⟩ := P.cubic
  obtain ⟨hg,u,hu,h₀⟩ := increasing I
  obtain ⟨j,dj,hh⟩ := extra I false R
  have hj := residualPos I R
  have h₂ := B.slope_eq B.yp ((hu.mul ((I.simple _).fun_pow 2)).add dj) hv
    (fun _ => divPos (b := false)) (fun _ => secondReading I false he)
    (testEq B false) B.right B.end_at
  have hy : G I false B.p*I.Aend B.p^2+J I false C B.p = test B false B.p := by
    apply mul_left_cancel₀ (divPos (b := false) B.yp).ne'
    rw [secondReading I false he B.yp,testEq B false _ B.yp,Data.q]
    linarith only [B.end_at]
  rw [← hy,← h₂]
  let k := min (2*B.p/(B.p-I.Ω)) (mean B.D B.p)
  have hl : k ≤ 2*B.p/(B.p-I.Ω) := min_le_left _ _
  have hn : k ≤ mean B.D B.p := min_le_right _ _
  rw [le_div_iff₀ I.kp] at hl
  change mean B.D B.p*J I false C B.p/B.p ≤ j at hh
  rw [div_le_iff₀ B.ppos] at hh
  norm_num [Aend]
  unfold k at *
  linarith only [hh,mul_le_mul_of_nonneg_right hn hj.le,
    mul_le_mul_of_nonneg_right hl (mul_pos (mul_pos hg (sq_pos_of_pos I.zp)) I.kp).le,
    mul_nonneg (mul_nonneg B.ppos.le h₀) (sq_nonneg (I.ζ*(B.p-I.Ω)))]

end
end SPR.N8.Tail56
