import SPR.N9.Scale667.Range

/-!
# Keeping both upper width bounds and the distance to the last root
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

def fact := (1-D.b)*(1-D.b*D.X)
def eu := D.fact/(1+D.X*(D.d/D.n))
def er := D.fact/(1+D.X*((1-D.b)+D.d*D.Y/D.n))

theorem un : D.d/D.n = D.u := (div_eq_iff D.np.ne').mpr (by rw [mul_comm]; exact D.nd.symm)
theorem rn : D.d*D.Y/D.n = D.r := by
  rw [← D.nd,mul_assoc,mul_comm D.u,D.Yu,mul_div_cancel_left₀ _ D.np.ne']

theorem edge_U : D.u-D.p < D.eu := by
  rw [eu,D.un,lt_div_iff₀ (add_pos zero_lt_one (mul_pos D.Xp D.up)),fact]
  have hs := mul_lt_mul_of_pos_right D.width D.Xp
  linear_combination hs - ((D.u-D.p)-(1-D.b))*D.XJ

theorem edge_R : D.d*D.U < D.er := by
  rw [D.dU,er,D.rn,lt_div_iff₀ (add_pos zero_lt_one
    (mul_pos D.Xp (add_pos (sub_pos.mpr D.bu) D.rp))),fact,w]
  have hs := mul_lt_mul_of_pos_right D.right D.Xp
  linear_combination hs - ((D.u-D.r)-(1-D.b))*D.XJ

theorem width_U : D.d*D.U < D.eu := by
  rw [D.dU,w]
  exact (sub_lt_sub_left D.pr _).trans D.edge_U

theorem offset_V : D.d-D.n*D.eu < D.V := by
  unfold V
  linarith only [mul_lt_mul_of_pos_left D.edge_U D.np,D.nd]

theorem pole_V : D.d*(D.s*D.Y+D.s-1) < D.V := by
  have hs := mul_lt_mul_of_pos_left D.left D.sp
  rw [mul_comm D.s D.R,D.rs] at hs
  have ht := mul_lt_mul_of_pos_left hs D.np
  unfold V
  rw [← D.nd]
  linarith only [ht,congrArg (fun x : ℝ ↦ D.n*D.s*x) D.Yu,
    mul_lt_mul_of_pos_left D.su (mul_pos D.np D.pp)]

end
end SPR.N9.LastSeven.Panel
