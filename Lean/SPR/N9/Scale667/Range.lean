import SPR.N9.Scale667.Base

/-!
# Strict range inequalities including the limit at either endpoint
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

theorem capA : D.A < 6 := by
  rw [A,d]
  have hh := add_pos zero_lt_one D.up
  have hp := D.up
  field_simp
  linarith only [D.gain_cap,mul_lt_mul_of_pos_right D.au D.up]

theorem capB : D.B+D.U < 2 := by
  have hh : D.n*(D.B+D.U) < 1 := by
    apply lt_of_mul_lt_mul_right _ D.up.le
    rw [mul_right_comm,D.nd,mul_add,D.dB,D.dU,w]
    linarith only [D.br]
  have ht : D.d*(D.B+D.U) < 1 := by
    rw [mul_add,D.dB,D.dU]
    exact D.bpw
  linarith only [hh,ht,congrArg (fun x : ℝ ↦ x*(D.B+D.U)) D.ds]

theorem height_A : (21+12*D.n)/(28+D.d*(21+12*D.n)) < D.A := by
  have hn := D.np
  have hd := D.dp
  rw [div_lt_iff₀ (by positivity)]
  have he := mul_lt_mul_of_pos_left D.lower (sq_pos_of_pos hn)
  have h₁ : D.n^2*((3/7+3/4*(1+D.u))*D.u*(1-D.a)) =
      (3/7*D.n+3/4)*D.d*(1-D.a) := by
    rw [← D.nd]
    linear_combination 3/4*D.n*D.u*(1-D.a)*D.ns
  rw [h₁,mul_left_comm _ D.a,← mul_pow,D.ns,one_pow,mul_one,← D.dA] at he
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [he]

theorem pole_A : D.s/(1+D.P*D.s) < D.a*D.X := by
  have h₁ := add_pos zero_lt_one (mul_pos D.Pp D.sp)
  rw [div_lt_iff₀ h₁]
  apply lt_of_mul_lt_mul_left _ (mul_pos D.Rp (zero_lt_one.trans D.jp)).le
  calc
    _ = D.J*D.u := by rw [mul_comm D.R,mul_assoc,D.rs]
    _ < _ := D.pole
    _ = _ := by
      rw [show D.R*D.J*(D.a*D.X*(1+D.P*D.s)) =
        D.X*D.J*D.a*(D.R+D.P*(D.R*D.s)) by ring,D.XJ,D.rs,D.Pu]
      ring

theorem pole_x : D.s/(1+D.P*D.s)/D.a < D.X := by
  rw [div_lt_iff₀ D.ap,mul_comm D.X]
  exact D.pole_A

theorem pole_a : D.s/(1+D.P*D.s)/D.d < D.A := by
  rw [div_lt_iff₀ D.dp,mul_comm D.A,D.dA]
  exact D.pole_A.trans (mul_lt_of_lt_one_right D.ap D.Xu)

end
end SPR.N9.LastSeven.Panel
