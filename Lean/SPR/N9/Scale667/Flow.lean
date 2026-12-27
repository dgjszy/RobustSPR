import SPR.N9.Scale667.Budget

/-!
# Removing the three auxiliary gain factors without loss of strictness
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

theorem flow_eq : D.flow = 1-D.n*D.U/(1+D.n*D.B) := by
  have he : (1+D.n*D.B)*D.u = D.u+D.b := by
    rw [add_mul,one_mul,mul_right_comm,D.nd,D.dB]
  have hh : D.n*D.U*D.u = D.w := by rw [mul_right_comm,D.nd,D.dU]
  have ht := add_pos D.up D.bp
  rw [flow,div_eq_iff ht.ne',sub_mul,one_mul]
  have hh' : D.n*D.U/(1+D.n*D.B)*(D.u+D.b) = D.w := by
    rw [← he,← mul_assoc,div_mul_cancel₀ _ (add_pos zero_lt_one (mul_pos D.np D.Bp)).ne',hh]
  rw [hh',w]
  ring

theorem flow_upper : D.flow ≤ 1 := by
  rw [D.flow_eq]
  exact sub_le_self _ (div_nonneg (mul_pos D.np D.Up).le
    (add_pos zero_lt_one (mul_pos D.np D.Bp)).le)

theorem SY : 0 < 1-D.Y*D.s := sub_pos.mpr
  ((mul_lt_of_lt_one_right D.Yp D.su).trans D.Ym)

theorem surge_eq : D.surge = 1+2*D.P*D.s/(1-D.Y*D.s) := by
  unfold surge
  congr 1
  rw [div_eq_div_iff (sub_pos.mpr D.rR).ne' D.SY.ne']
  apply mul_right_cancel₀ D.up.ne'
  rw [show 2*(D.r+D.b)*(1-D.Y*D.s)*D.u =
      2*(D.r+D.b)*(D.u-D.Y*D.u*D.s) by ring,D.Yu,
    show 2*D.P*D.s*(D.R-D.r)*D.u = 2*(D.P*D.u)*(D.R*D.s-D.r*D.s) by ring,
    D.rs,D.Pu]

theorem rate_cap :
    D.rate ≤ D.n*D.B/(D.V+D.n*D.B)*((D.Y+D.n*D.A)/D.Y) := by
  have hh : (D.Y+D.n*D.A)/D.Y = (D.r+D.a)/D.r := by
    rw [div_eq_div_iff D.Yp.ne' D.rp.ne']
    conv_lhs => rw [← D.Yu]
    rw [add_mul,mul_assoc D.n,mul_left_comm D.A]
    linarith only [congrArg (fun v ↦ D.Y*v) D.Yu,congrArg (fun v ↦ v*D.Y*D.A) D.nd,
      congrArg (fun v ↦ v*D.Y) D.dA]
  have hb : D.b ≤ D.B := by rw [← D.dB]; exact mul_le_of_le_one_left D.Bp.le D.du.le
  have he : D.b/(D.p+D.b) ≤ D.n*D.B/(D.V+D.n*D.B) := by
    rw [div_le_div_iff₀ (add_pos D.pp D.bp) (add_pos D.Vp (mul_pos D.np D.Bp)),V]
    linarith only [mul_le_mul_of_nonneg_right hb (mul_pos D.np D.pp).le]
  rw [hh]
  convert mul_le_mul_of_nonneg_right he (div_pos (add_pos D.rp D.ap) D.rp).le using 1
  simp only [rate,div_eq_mul_inv,mul_inv_rev]
  ring

end
end SPR.N9.LastSeven.Panel
