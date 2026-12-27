import SPR.N8.Horizontal.Readings

/-!
# The five scalar coordinates

The two independent exact readings determine the same scaled height s.
The scale τ and the vertical coordinate η are both strictly interior.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


/-- Projected constraints shared by octic and nonic sheets. G is the ratio
of the extra linear factor at the two poles, with G = 1 in the octic case.
The interior reading is passed separately because its degree matters. -/
structure Joint extends Frame where
  N : ℝ
  np : 0 < N
  nh : N < h
  G : ℝ
  gp : 0 < G
  gt : G ≤ 1
  product : G *  (A*B*f*h)^2 = I*P*L*R*a*k^2*r
  contact : s*A*B*f*h = u*v*k^2*N
  fee : (1-A)*(1-B)*(1+3*(s/f)) < toFrame.price
  fee' : (1-A)*(1-B)*(1-s/f) < toFrame.price*(1-1/R)
  early : G * toFrame.tangent N ≤ toFrame.mass * toFrame.debit
  first : ∀ z, 0 ≤ z → k*z < 1 →
    toFrame.left z * toFrame.right (1/k) * (1+s*z)^4 <
      toFrame.ceiling 1 z * (1+s*(1/k))^4
  last : ∀ μ, 0 ≤ μ → μ < 1 →
    (1+s*I*(-μ))*(1-k*(-μ))*(1+(-μ))*(1+s*(L/G)*(-μ)) * toFrame.right (-1) * (1-s*O*μ)^4 <
      toFrame.square 1 (-μ) * (1-s*O)^4


namespace Frame

theorem rich (F : Frame) : 1 < F.mass :=
  F.ltR.trans (lt_mul_of_one_lt_left F.RP (one_lt_mul_of_lt_of_le F.ltL
    ((one_lt_mul_of_lt_of_le ((one_lt_div F.AP).mpr F.ai)
      ((one_lt_div F.bp).mpr F.bp').le).le) |>.trans_eq (mul_comm _ _)))

theorem debit_pos (F : Frame) : 0 < F.debit := by
  have := F.sp
  have := F.fp
  have := F.hp
  have := F.kp
  have := F.up
  have := F.vp
  unfold debit
  positivity

end Frame

def Readings.joint (F : Readings) : Joint :=
  ⟨F.toFrame,F.N,F.np,F.nh,1,zero_lt_one,le_rfl,by rw [one_mul,F.product],F.contact,F.fee,F.fee',
   by rw [one_mul]; exact F.early.trans (le_mul_of_one_le_left F.debit_pos.le F.toFrame.rich.le),
   F.first,by intro μ hm ht; rw [div_one]; exact F.last μ hm ht⟩

/-- Normalization identities and positive choices of the scales. -/
structure Scale extends Joint where
  w : ℝ
  η : ℝ
  τ : ℝ
  wp : 0 < w
  ep : 0 < η
  tp : 0 < τ
  side : w^2*r = f*h^2
  center : a*η = u*v
  level : s = η*w^2*τ

def Joint.scale (F : Joint) : Scale := by
  let w := Real.sqrt (F.f*F.h^2/F.r)
  let η := F.u*F.v/F.a
  have hw := div_pos (mul_pos F.fp (sq_pos_of_pos F.hp)) F.rp
  have h₁ : 0 < w := Real.sqrt_pos.2 hw
  have h₂ : 0 < η := div_pos (mul_pos F.up F.vp) F.ap
  refine ⟨F,w,η,F.s/(η*w^2),h₁,h₂,div_pos F.sp (by positivity),?_,?_,?_⟩
  · rw [show w^2 = F.f*F.h^2/F.r from Real.sq_sqrt hw.le,div_mul_cancel₀ _ F.rp.ne']
  · exact mul_div_cancel₀ _ F.ap.ne'
  · exact (mul_div_cancel₀ _ (show η*w^2 ≠ 0 by positivity)).symm

abbrev Readings.scale (F : Readings) := F.joint.scale

namespace Scale

variable (F : Scale)

def J := F.η*F.w^2
def m := F.a*(F.k/F.w)^2
def z := F.η*F.w*F.τ
def height := 1+F.w^2+F.k*(1+F.a*F.η)

theorem jp : 0 < F.J := mul_pos F.ep (sq_pos_of_pos F.wp)
theorem mp : 0 < F.m := mul_pos F.ap (sq_pos_of_pos (div_pos F.kp F.wp))
theorem zp : 0 < F.z := mul_pos (mul_pos F.ep F.wp) F.tp

theorem ev : F.η < F.v := by
  apply lt_of_mul_lt_mul_left _ F.ap.le
  rw [F.center]
  exact mul_lt_mul_of_pos_right F.ua F.vp

theorem et : F.η < 1 := F.ev.trans F.vt

theorem sum : F.a + F.η ≤ F.u + F.v := by
  apply le_of_mul_le_mul_left _ F.ap
  linarith only [F.center,mul_pos (sub_pos.mpr F.ua) (sub_pos.mpr F.av)]

theorem total : F.u + F.v ≤ 1 + F.a * F.η := by
  rw [F.center]
  linarith only [mul_pos (sub_pos.mpr F.ut) (sub_pos.mpr F.vt)]

theorem hw : F.h < F.w := by
  apply lt_of_pow_lt_pow_left₀ 2 F.wp.le
  apply lt_of_mul_lt_mul_right _ F.rp.le
  rw [F.side,mul_comm F.f]
  exact mul_lt_mul_of_pos_left F.rf (sq_pos_of_pos F.hp)

theorem wf' : F.w ^ 2 < F.f * F.h := by
  apply lt_of_mul_lt_mul_right _ F.rp.le
  rw [F.side,sq,← mul_assoc]
  exact mul_lt_mul_of_pos_left F.hr (mul_pos F.fp F.hp)

theorem wf : F.w < F.f := by
  apply lt_of_mul_lt_mul_right _ F.wp.le
  rw [← sq]
  exact F.wf'.trans (mul_lt_mul_of_pos_left F.hw F.fp)

theorem wt : F.w < 1 := F.wf.trans F.ft

theorem jt : F.J < 1 := by
  exact (mul_lt_of_lt_one_left (sq_pos_of_pos F.wp) F.et).trans
    (pow_lt_one₀ F.wp.le F.wt (by decide))

theorem rw' : F.w ^ 2 < F.r * F.f := F.wf'.trans
  ((mul_lt_mul_of_pos_left F.hr F.fp).trans_eq (mul_comm _ _))

theorem wr : F.w ^ 2 < F.r := F.rw'.trans (mul_lt_of_lt_one_right F.rp F.ft)

theorem sw : F.s = F.w * F.z := by rw [F.level,z]; ring
theorem zt : F.z < 1 := by
  apply lt_of_mul_lt_mul_left _ F.wp.le
  rw [← F.sw,mul_one]
  exact F.sh.trans F.hw

end Scale

end
end SPR.N8.Horizontal

