import SPR.N9.Scale667.Edges

/-!
# The square comparison expressed on a unit height scale
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

def basic := (D.A+D.B)*(1-D.s)+D.A*D.B*D.s
def cash₂ := D.U-D.basic

theorem raw_cost : D.d*D.cost = D.d+D.n*D.s := by
  unfold cost s
  rw [mul_add,mul_one,mul_div_assoc',← mul_div_assoc,D.nd,mul_one]

theorem basic_eq : D.d*D.cash₂ = D.cash := by
  have he : D.cash = D.w-D.a*D.b*D.cost-(D.a+D.b-D.a*D.b)*(1-D.s) := rfl
  rw [cash₂,basic,mul_sub,D.dU,he]
  rw [← D.dA,← D.dB]
  have hs : D.d*D.cost = D.d+(1-D.d)*D.s := D.raw_cost
  linear_combination D.d*D.A*D.B*hs

theorem cash₂p : D.basic < D.U :=
  sub_pos.mp (pos_of_mul_pos_right (D.basic_eq.symm ▸ D.paid) D.dp.le)

theorem inner : D.w/D.r = D.n*D.U/D.Y := by
  rw [div_eq_div_iff D.rp.ne' D.Yp.ne',← D.Yu,mul_comm D.Y D.u]
  rw [show D.n*D.U*(D.u*D.Y) = D.n*D.u*D.U*D.Y by ring,D.nd,D.dU]

theorem square_norm :
    4*D.A*D.B*D.A*(D.d+D.n*D.s)*(1-D.s+D.n*D.U/D.Y) < D.cash₂^2 := by
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos D.dp).le
  rw [← D.raw_cost,← D.inner,← mul_pow,D.basic_eq]
  convert D.square using 1
  change _ = 4*D.a*D.b*D.a*D.cost*(1-D.s+D.w/D.r)
  rw [← D.dA,← D.dB]
  ring

end
end SPR.N9.LastSeven.Panel
