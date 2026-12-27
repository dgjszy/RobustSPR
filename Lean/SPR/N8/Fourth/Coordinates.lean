import SPR.N8.Fourth.Window

/-!
# Four independent coordinates for the compact search
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

def t := F.B/F.V
def r := F.U/F.B
def y := F.V/F.D
def x := F.t*F.r
def z := F.x*F.y
def k := (1+F.s)^2
def κ := F.A*F.B^2/(F.P*F.U*F.V)
def R := (F.D+F.B)^2*F.s^2/((F.D-F.U)*(F.D-F.V))

theorem tp : 0 < F.t := div_pos F.bp F.vp
theorem rp : 0 < F.r := div_pos F.up F.bp
theorem yp : 0 < F.y := div_pos F.vp F.dp
theorem yt : F.y < 1 := (div_lt_one F.dp).mpr F.vd
theorem xp : 0 < F.x := mul_pos F.tp F.rp
theorem zp : 0 < F.z := mul_pos F.xp F.yp
theorem kp : 0 < F.k := sq_pos_of_pos (add_pos one_pos F.sp)
theorem ko : 1 < F.k := by unfold k; nlinarith only [F.sp,sq_nonneg F.s]
theorem kp' : F.k < F.κ := F.price
theorem κp : 0 < F.κ := F.kp.trans F.kp'

theorem tv : F.t * F.V = F.B := div_mul_cancel₀ _ F.vp.ne'
theorem rb : F.r * F.B = F.U := div_mul_cancel₀ _ F.bp.ne'
theorem yd : F.y * F.D = F.V := div_mul_cancel₀ _ F.dp.ne'
theorem xv : F.x * F.V = F.U := by rw [x,mul_comm F.t,mul_assoc,F.tv,F.rb]
theorem zd : F.z * F.D = F.U := by rw [z,mul_assoc,F.yd,F.xv]
theorem xt : F.x < 1 := by
  apply lt_of_mul_lt_mul_right _ F.vp.le
  rw [F.xv,one_mul]
  exact F.uv
theorem zt : F.z < 1 := (mul_lt_of_lt_one_left F.yp F.xt).trans F.yt
theorem de : 1 - F.s ^ 2 = F.D := by rw [F.ss]; ring

theorem angle : F.κ * F.r * F.P = F.A * F.t := by
  have := F.bp
  have := F.pp
  have := F.up
  have := F.vp
  unfold κ r t
  field_simp

theorem strict : F.t < F.κ * F.r := by
  apply lt_of_mul_lt_mul_right _ F.pp.le
  rw [F.angle,mul_comm]
  exact mul_lt_mul_of_pos_right F.pa F.tp

theorem lower : F.κ * F.r * F.V < F.A := by
  apply lt_of_mul_lt_mul_right _ F.pp.le
  rw [mul_right_comm,F.angle,mul_assoc,F.tv]
  exact mul_lt_mul_of_pos_left F.bP F.ap

theorem basic : F.k * F.r * F.V < F.A :=
  (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right F.kp' F.rp) F.vp).trans F.lower

theorem R_eq :
    F.R = (F.s * (1 + F.t * F.y)) ^ 2 / ((1 - F.z) * (1 - F.y)) := by
  have := F.dp
  have := sub_pos.mpr F.zt
  have := sub_pos.mpr F.yt
  have ha : F.D+F.B = F.D*(1+F.t*F.y) := by
    rw [mul_add,mul_one,mul_comm F.D (F.t*_ ),mul_assoc,F.yd,F.tv]
  have hb : F.D-F.U = F.D*(1-F.z) := by rw [mul_sub,mul_one,mul_comm F.D F.z,F.zd]
  have hc : F.D-F.V = F.D*(1-F.y) := by rw [mul_sub,mul_one,mul_comm F.D F.y,F.yd]
  rw [R,ha,hb,hc]
  field_simp

end Window

end
end SPR.N8.Fourth
