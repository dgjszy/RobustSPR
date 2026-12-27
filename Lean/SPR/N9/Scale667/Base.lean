import SPR.N9.Panel667.Gain

/-!
# Bounded coordinates for both height orders
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

def d := D.u/(1+D.u)
def n := 1-D.d
def s := D.u/D.R
def A := D.a/D.d
def B := D.b/D.d
def U := D.w/D.d
def X := 1/D.J
def Y := 1-D.n*D.U
def P := D.Y+D.n*D.B
def V := D.n*D.p

theorem dp : 0 < D.d := div_pos D.up (add_pos zero_lt_one D.up)
theorem du : D.d < 1 := (div_lt_one (add_pos zero_lt_one D.up)).mpr (by linarith)
theorem np : 0 < D.n := sub_pos.mpr D.du
theorem nu : D.n < 1 := sub_lt_self _ D.dp
theorem sp : 0 < D.s := div_pos D.up D.Rp
theorem su : D.s < 1 := (div_lt_one D.Rp).mpr D.ur
theorem Ap : 0 < D.A := div_pos D.ap D.dp
theorem Bp : 0 < D.B := div_pos D.bp D.dp
theorem Up : 0 < D.U := div_pos D.wp D.dp
theorem Xp : 0 < D.X := div_pos zero_lt_one (zero_lt_one.trans D.jp)
theorem Xu : D.X < 1 := (div_lt_one (zero_lt_one.trans D.jp)).mpr D.jp
theorem Vp : 0 < D.V := mul_pos D.np D.pp
theorem ds : D.n + D.d = 1 := sub_add_cancel _ _
theorem ns : D.n*(1+D.u) = 1 := by
  have hp := add_pos zero_lt_one D.up
  unfold n d
  field_simp
  ring
theorem nd : D.n*D.u = D.d := by linarith only [D.ns,D.ds]
theorem dA : D.d*D.A = D.a := mul_div_cancel₀ _ D.dp.ne'
theorem dB : D.d*D.B = D.b := mul_div_cancel₀ _ D.dp.ne'
theorem dU : D.d*D.U = D.w := mul_div_cancel₀ _ D.dp.ne'
theorem XJ : D.X*D.J = 1 := div_mul_cancel₀ _ (zero_lt_one.trans D.jp).ne'
theorem rs : D.R*D.s = D.u := mul_div_cancel₀ _ D.Rp.ne'
theorem Yu : D.Y*D.u = D.r := by
  rw [Y,sub_mul,one_mul,mul_right_comm,D.nd,D.dU,w]
  ring
theorem Yp : 0 < D.Y := pos_of_mul_pos_left (D.Yu.symm ▸ D.rp) D.up.le
theorem Ym : D.Y < 1 := sub_lt_self _ (mul_pos D.np D.Up)
theorem Pp : 0 < D.P := add_pos D.Yp (mul_pos D.np D.Bp)
theorem Pu : D.P*D.u = D.r+D.b := by
  rw [P,add_mul,D.Yu,mul_right_comm,D.nd,D.dB]

end
end SPR.N9.LastSeven.Panel
