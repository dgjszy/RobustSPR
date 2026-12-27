import SPR.N9.Pole44.Axis
import SPR.N9.Pole44.Input

/-!
# Exact transportation of the increasing product into the right window
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial

namespace Frame

variable (B : Frame)

theorem low_w : B.P.H B.P.w = B.P.H B.P.s * low B.G (-B.G.w) := by
  simpa only [show B.atT (-B.G.w) = B.P.w from by rw [atT,mul_neg,B.w];ring]
    using B.axisH (-B.G.w)

theorem cost : B.G.θ * (-B.P.H B.P.s) < B.P.D B.P.w := by
  have h := B.P.thirdEq.symm.trans_gt B.P.Ew
  have he := pos_of_mul_pos_right h B.P.Tw.le
  have hh : B.G.θ ≤ low B.G (-B.G.w) := by
    have hp := sub_pos.mpr ((div_lt_one B.G.ip).mpr B.G.wi)
    unfold low Geometry.θ
    simp only [mul_neg,neg_div,sub_neg_eq_add,← sub_eq_add_neg]
    rw [mul_comm (1-_/_)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    refine le_trans ?_ (le_mul_of_one_le_right
      (add_pos zero_lt_one (mul_pos B.G.Kp B.G.wp)).le
      (le_add_of_nonneg_right (mul_pos B.G.Np B.G.wp).le))
    rw [mul_comm B.G.w]
    exact add_le_add_right (mul_le_mul_of_nonneg_right B.G.yK.le B.G.wp.le) _
  rw [B.low_w] at he
  linarith only [he,mul_le_mul_of_nonneg_right hh B.Hneg.le]

theorem window (A : B.Source) (t : ℝ) (ht : 0 < t) (hd : B.G.d * t < 1) :
    (1-B.G.w)*B.G.θ*(1-B.G.d*t)*(1-B.G.j*t)*(1+t/B.G.c) < B.Q.Z t := by
  have hp : 0 < B.atT t := add_pos B.sp (mul_pos B.rp ht)
  have hw : B.P.w ≤ B.atT t := B.P.ws.le.trans (le_add_of_nonneg_right (mul_pos B.rp ht).le)
  have hj := mul_lt_mul_of_pos_right (B.G.jh.trans (B.G.hy.trans B.G.yd)) ht
  have ho := mul_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr (hj.trans hd)))
    (add_pos zero_lt_one (div_pos ht B.G.cp))
  have hw₁ : B.P.s * (1-B.G.w) < B.P.w := by
    have he : B.R < B.P.s := sub_lt_self _ B.P.rp
    linarith only [B.w,mul_lt_mul_of_pos_right he B.G.wp]
  have hh := (mul_lt_mul_of_pos_right hw₁
    (mul_pos (Shape.theta B.G) B.Hneg)).trans
    ((mul_lt_mul_of_pos_left B.cost B.P.wp).trans_le (A.monoD B.P.wp hw))
  rw [B.step] at hh
  have he := sub_nonneg.mp (A.weak _ hp)
  rw [B.axisT,B.axisS] at he
  apply lt_of_mul_lt_mul_left _ B.Spos.le
  refine lt_of_lt_of_le ?_ he
  rw [← B.axis A]
  unfold od
  rw [B.step]
  apply lt_of_mul_lt_mul_left _ B.sp.le
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos B.Tpos ho)]

end Frame

namespace Frame

variable (B : Frame)

def scale := B.lead/B.S B.P.s

theorem scale_pos : 0 < B.scale := div_pos B.lp B.Spos
theorem scale_eq : B.S B.P.s * B.scale = B.lead := mul_div_cancel₀ _ B.Spos.ne'

variable (A : B.Source)

include A

theorem transfer (t : ℝ) :
    -(B.P.T (B.atT t) * B.P.H (B.atT t)) = B.S B.P.s * (od B.G t * low B.G t) := by
  rw [B.axisT,B.axisH,← B.axis A]
  ring

theorem lower (t : ℝ) :
    B.Q.Z t = od B.G t * low B.G t +
      ev B.G t * (B.scale * B.F (B.atT t) - B.scale * A.E (B.atT t)) := by
  have h := A.eq (B.atT t)
  rw [B.upper,B.axisS,B.axisX,sub_eq_add_neg,B.transfer A] at h
  apply mul_left_cancel₀ B.Spos.ne'
  linear_combination h - ev B.G t*(B.F (B.atT t)-A.E (B.atT t))*B.scale_eq

theorem touch :
    ev B.G (-B.G.b) * (B.scale * B.F (B.atT (-B.G.b)))+
      od B.G (-B.G.b) * low B.G (-B.G.b) = 0 := by
  have h := B.P.secondEq
  rw [B.upper,← B.second_node,B.axisX] at h
  apply mul_left_cancel₀ B.Spos.ne'
  rw [mul_zero,mul_add,← B.transfer A]
  linear_combination h + ev B.G (-B.G.b)*B.F (B.atT (-B.G.b))*B.scale_eq

omit A

def readings (A : B.Source) : Input B.Q := by
  refine ⟨fun t => B.scale*B.F (B.atT t),fun t => B.scale*A.E (B.atT t),
    ?_,?_,B.lower A,B.touch A,?_,B.window A⟩
  · have he := A.smooth
    unfold F atT
    fun_prop
  · simp only [B.center,B.second_node]
    exact mul_le_mul_of_nonneg_left (A.monoE B.P.bp B.P.bs.le) B.scale_pos.le
  · simp only [B.center,B.second_node]
    convert mul_lt_mul_of_pos_left B.upper_bound B.scale_pos using 1
    ring

end Frame
end
end SPR.N9.Pole44
