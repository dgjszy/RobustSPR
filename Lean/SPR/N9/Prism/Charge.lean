import SPR.N9.Prism.Transform
import SPR.N9.Prism.Weight

/-!
# Reading the same width at both poles and at one interior point
-/

namespace SPR.N9.Prism

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p


open Filter Topology

theorem identity {y z : ℝ} (h : y + F.s * z ≠ 0) :
    F.square y z = C.value y z + y * z * P.weight F y z := by
  apply mul_left_cancel₀ P.pos_d.ne'
  rw [mul_add,← p.q_form h,← p.s_form h]
  exact P.gap_form F h

theorem lead :
    P.weight F 1 0 ≤ 2 * (F.f + F.h + F.k * (1 + F.u * F.v)) := by
  have hv : DifferentiableAt ℝ (P.weight F 1) 0 := by
    unfold Model.weight node
    fun_prop (disch := norm_num)
  have he := F.square_head.same C.value_head hv (by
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
    2 * (F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2 * (1 / (F.s * F.A) + 1 / (F.s * F.B) + 1 / F.f +
      1 / F.h-
      (C.m / (C.e ^ 2 * F.s) + C.n / (C.g ^ 2 * F.s) - 1 / (F.u * F.k) - 1 / (F.v * F.k))) =
        P.weight F 0 1 := by
  have hs := F.sp
  have hv : DifferentiableAt ℝ (fun y => P.weight F y 1) 0 := by
    unfold Model.weight node
    fun_prop (disch := simp [hs.ne'])
  have he := F.square_tail.same C.value_tail hv (by
    filter_upwards [eventually_ne_nhds (show (0:ℝ) ≠ -F.s by linarith)] with y hy
    have hp : y+F.s*1 ≠ 0 := by rw [mul_one]; exact fun h => hy (eq_neg_of_add_eq_zero_left h)
    rw [p.identity hp,mul_one])
  rw [← p.contact,show F.s*(F.s*F.A*F.B*F.f*F.h) = F.s^2*F.A*F.B*F.f*F.h by ring] at he
  linarith only [he]

end View

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem paid {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 < y + F.s * z) :
    P.weight F y z ≤ 2 * (F.f + F.h + F.k * (1 + F.u * F.v)) * (y + F.h * z) *
        (y + F.s * z) ^ 5 := by
  have hp := F.hp
  exact (p.weight_bound hy hz he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right p.lead (by positivity)) (pow_nonneg he.le _))

theorem early : F.tangent C.N ≤ F.debit := by
  apply C.boundary
  have hh : 0 < 0+F.s*1 := by simpa using F.sp
  have hg := p.paid le_rfl zero_le_one hh
  simp only [mul_one,zero_add] at hg
  exact p.last.trans_le hg

theorem middle : F.square (F.k + F.s) 1 ≤
    F.ceiling (F.k + F.s) 1 + F.bill (F.k + F.s) 1 := by
  have hs := F.sp
  have hk := F.kp
  have h := add_pos hk hs
  have ht : 0 < F.k+F.s+F.s*1 := by positivity
  rw [p.identity ht.ne']
  apply add_le_add (C.ceiling h.le zero_le_one)
  have he := mul_le_mul_of_nonneg_left (p.paid h.le zero_le_one ht) (mul_nonneg h.le zero_le_one)
  exact he.trans_eq (by unfold Frame.bill; ac_rfl)

end View

end
end SPR.N9.Prism

