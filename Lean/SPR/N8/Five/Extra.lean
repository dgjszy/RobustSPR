import SPR.N8.Five.Product

/-!
# The nonnegative right derivative of the extra term
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

def J (F : ℝ[X]) (C : ℝ → ℝ) (t : ℝ) :=
  (I.ω)⁻¹ * B.D.eval t * cubicDiv F t * (C t / t ^ 3) * I.M t

theorem upPoly {F : ℝ[X]} (w : Width F) (d : F.natDegree ≤ 3) {p : ℝ} (hp : 0 < p) :
    Up p (fun t => F.eval t) :=
  ⟨w.pos _ hp,_,F.hasDerivAt p,SPR.N7.cubicWidth_derivative_nonneg d w.coeff hp.le⟩

theorem upFrac {a p : ℝ} (ha : 0 < a) (hp : a < p) : Up p (frac 0 a) := by
  have h := sub_pos.mpr (ha.trans hp)
  exact ⟨div_pos (sub_pos.mpr hp) h,_,fracDerivative (ha.trans hp) a,
    div_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg _)⟩

theorem upConst {a : ℝ} (ha : 0 < a) (p : ℝ) : Up p (fun _ => a) :=
  ⟨ha,_,hasDerivAt_const p a,le_rfl⟩

theorem upC {C : ℝ → ℝ} (R : Form.Rising C (1 + I.ζ) 0 B.τ I.β I.Ω) :
    Up B.p (fun t => C t / t ^ 3) := by
  have h₁ := upFrac R.ui (R.iv.trans (I.tb.trans (I.bo.trans I.op)))
  have h₂ := upFrac (B.τp.trans R.vj) (R.jx.trans (I.bo.trans I.op))
  have h₃ := upFrac (I.bp.trans R.xk) (R.ky.trans I.op)
  have he : (fun t => C t/t^3) =
      fun t => (1+I.ζ)*frac 0 R.i t*frac 0 R.j t*frac 0 R.k t := by
    funext t
    simp only [R.eq,frac,sub_zero,div_eq_mul_inv]
    ring
  rw [he]
  exact (((upConst (add_pos zero_lt_one I.zp) B.p).mul h₁).mul h₂).mul h₃

theorem extra {F : ℝ[X]} (w : Width F) (d : F.natDegree ≤ 3)
    {C : ℝ → ℝ} (R : Form.Rising C (1 + I.ζ) 0 B.τ I.β I.Ω) :
    Up B.p (I.J F C) := by
  have ht := (widthGain B.pm' B.mp (χp B) (χz B) I.kp I.kl w d).up
  have hh := (upConst (inv_pos.mpr I.wp) B.p).mul (upPoly B.dw B.dd B.ppos)
  exact ((hh.mul ht).mul (I.upC R)).mul I.mainFactor.up

end Interp

end
end SPR.N8.Five
