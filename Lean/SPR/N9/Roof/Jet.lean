import SPR.N9.Roof.Gap

/-!
# Two first derivatives with the affine factors kept
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

open Filter Topology

theorem lead :
    P.weight F 1 0 ≤ 2 * (F.f + F.h + F.k * (1 + F.u * F.v)) + F.s*(P.G-P.T) := by
  have hv : DifferentiableAt ℝ (P.weight F 1) 0 := by
    unfold Model.weight node
    fun_prop (disch := simp)
  have he := ((Jet.head (F.s*P.G)).mul F.square_head).same
    ((Jet.head (F.s*P.T)).mul C.value_head) hv (by
    filter_upwards [eventually_ne_nhds (show (0:ℝ) ≠ -1/F.s by
      exact Ne.symm (div_ne_zero (by norm_num) F.sp.ne'))] with z hz
    have hs := F.sp
    have hp : 1+F.s*z ≠ 0 := by
      intro ht
      apply hz
      rw [eq_div_iff hs.ne']
      linarith only [ht]
    rw [p.identity hp,one_mul])
  have hm := mul_le_mul_of_nonneg_left C.am F.sp.le
  have hn := mul_le_mul_of_nonneg_left C.tn F.sp.le
  have ht := mul_nonneg (sub_nonneg.mpr F.ut.le) (sub_nonneg.mpr F.vt.le)
  linarith only [he,hm,hn,mul_nonneg F.kp.le ht]

theorem last :
    2 * (F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2 * P.G *
      (F.s * C.diff + (1/(2*P.G) - 1/(2*P.T))) = P.weight F 0 1 := by
  have hs := F.sp
  have hv : DifferentiableAt ℝ (fun y => P.weight F y 1) 0 := by
    unfold Model.weight node
    fun_prop (disch := simp [hs.ne'])
  have hj := (Jet.tail (mul_pos F.sp P.gp).ne').mul F.square_tail
  have hk := (Jet.tail (mul_pos F.sp P.tp).ne').mul C.value_tail
  have he := hj.same hk hv (by
    filter_upwards [eventually_ne_nhds (show (0:ℝ) ≠ -F.s by linarith)] with y hy
    have hp : y+F.s*1 ≠ 0 := by rw [mul_one]; exact fun h => hy (eq_neg_of_add_eq_zero_left h)
    rw [p.identity hp,mul_one y])
  have hq := p.identity (show (0:ℝ)+F.s*1 ≠ 0 by simpa using F.sp.ne')
  rw [zero_mul,zero_mul,add_zero] at hq
  rw [← hk.val,← hq,hj.val] at he
  have hg := P.gp
  have ht := P.tp
  have h₁ : F.s*(1/(F.s*P.G)) = 2*(1/(2*P.G)) := by field_simp
  have h₂ : F.s*(1/(F.s*P.T)) = 2*(1/(2*P.T)) := by field_simp
  unfold Images.diff
  linarith only [he,congrArg (fun t => t*P.G*(F.s^2*F.A*F.B*F.f*F.h)^2) h₁,
    congrArg (fun t => t*P.G*(F.s^2*F.A*F.B*F.f*F.h)^2) h₂]
end View
end
end SPR.N9.Roof

