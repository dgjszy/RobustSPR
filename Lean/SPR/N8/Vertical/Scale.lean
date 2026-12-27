import SPR.N8.Vertical.Data

/-!
# The five scalar coordinates

The two independent exact readings determine the same scaled height s.
The scale τ and the vertical coordinate η are both strictly interior.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section


/-- Normalization identities and positive choices of the scales. -/
structure Scale extends Data where
  w : ℝ
  η : ℝ
  τ : ℝ
  wp : 0 < w
  ep : 0 < η
  tp : 0 < τ
  side : w^2*r = f*h^2
  center : a*η = u*v
  level : s = η*w^2*τ

def Data.scale (F : Data) : Scale := by
  let w := Real.sqrt (F.f*F.h^2/F.r)
  let η := F.u*F.v/F.a
  have hw := div_pos (mul_pos F.fp (sq_pos_of_pos F.hp)) F.rp
  have h₁ : 0 < w := Real.sqrt_pos.2 hw
  have h₂ : 0 < η := div_pos (mul_pos F.up F.vp) F.ap
  refine ⟨F,w,η,F.s/(η*w^2),h₁,h₂,div_pos F.sp (by positivity),?_,?_,?_⟩
  · rw [show w^2 = F.f*F.h^2/F.r from Real.sq_sqrt hw.le,div_mul_cancel₀ _ F.rp.ne']
  · exact mul_div_cancel₀ _ F.ap.ne'
  · exact (mul_div_cancel₀ _ (show η*w^2 ≠ 0 by positivity)).symm

namespace Scale

variable (F : Scale)

def x := F.s/F.k
def Λ := F.I/F.A*(F.P/F.B)
def J := F.η*F.w^2
def m := F.a*(F.k/F.w)^2
def z := F.η*F.w*F.τ
def height := 1+F.w^2+F.k*(1+F.a*F.η)

theorem xp : 0 < F.x := div_pos F.sp F.kp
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
end SPR.N8.Vertical

