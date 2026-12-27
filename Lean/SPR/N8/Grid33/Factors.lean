import SPR.N8.Grid33.Physical

/-!
# Factorization at the actual roots of the four endpoint axes
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Physical

variable {K : Box 8} {u : Shift.Run K} (T : Physical u)

theorem ep : 0 < T.η := T.rp.trans T.re
theorem xip : 0 < T.ξ := T.ep.trans T.ex
theorem pp : 0 < T.π := T.xip.trans T.xp
theorem ip : 0 < T.i := T.pp.trans T.pi
theorem Ap : 0 < T.A := T.ip.trans T.iA
theorem kp : 0 < T.k := T.Ap.trans T.Ak
theorem Yp : 0 < T.Y := T.kp.trans T.kY
theorem gp : 0 < T.γ := T.Yp.trans T.Yg
theorem np : 0 < T.n := T.gp.trans T.gn
theorem Np : 0 < T.N := T.np.trans T.nN
theorem dp : 0 < T.δ := T.Np.trans T.Nd

theorem rπ : T.ρ < T.π := T.re.trans (T.ex.trans T.xp)
theorem xi : T.ξ < T.i := T.xp.trans T.pi
theorem ei : T.η < T.i := T.ex.trans T.xi
theorem ik : T.i < T.k := T.iA.trans T.Ak
theorem iY : T.i < T.Y := T.ik.trans T.kY
theorem pg : T.π < T.γ := T.pi.trans (T.iY.trans T.Yg)
theorem kn : T.k < T.n := T.kY.trans (T.Yg.trans T.gn)
theorem YN : T.Y < T.N := T.Yg.trans (T.gn.trans T.nN)
theorem AN : T.A < T.N := T.Ak.trans (T.kY.trans T.YN)
theorem YO : T.Y < T.O := T.YN.trans (T.Nd.trans T.dO)
theorem gd : T.γ < T.δ := T.gn.trans (T.nN.trans T.Nd)

theorem atLower (t : ℝ) : u.A.eval t = -t*(T.i-t)*(T.Y-t)*(T.O-t) := by
  rw [quartic (lowerForm u) u.lower_zero T.e₂ T.e₃ T.e₄ T.ip T.iY T.YO]
  ring

theorem atUpper (t : ℝ) : u.F.eval t = (T.ρ-t)*(T.π-t)*(T.γ-t)*(T.δ-t) := by
  rw [quartic (upperForm u) T.f₁ T.f₂ T.f₃ T.f₄ T.rπ T.pg T.gd,one_mul]

theorem atMinus : 0 < -(u.H false).coeff 3 ∧ ∀ t, (u.H false).eval t =
    -(u.H false).coeff 3 * ((T.η-t)*(T.k-t)*(T.n-t)) :=
  cubic (Form.poly (Shift.odd_degree K u.α false)) (u.odd_zero false)
    T.h₁ T.h₂ T.h₃ T.ep (T.ei.trans T.ik) T.kn

theorem atPlus : 0 < -(u.H true).coeff 3 ∧ ∀ t, (u.H true).eval t =
    -(u.H true).coeff 3 * ((T.ξ-t)*(T.A-t)*(T.N-t)) :=
  cubic (Form.poly (Shift.odd_degree K u.α true)) (u.odd_zero true)
    T.g₁ T.g₂ T.g₃ T.xip (T.xi.trans T.iA) T.AN

theorem atDivided (t : ℝ) : (Shift.quotient u.base.stable).eval t =
    -(T.i-t)*(T.Y-t)*(T.O-t) := by
  have he (w : ℝ) (hp : 0 < w) (ha : u.A.eval w = 0) :
      (Shift.quotient u.base.stable).eval w = 0 := by
    rw [u.factor,eval_mul,eval_X] at ha
    exact (mul_eq_zero.mp ha).resolve_left hp.ne'
  have hd : Form 3 1 (fun t => (Shift.quotient u.base.stable).eval t) :=
    ⟨_,Shift.quotient_degree _,Shift.quotient_top _,fun _ => rfl⟩
  rw [hd.cubic (he _ T.ip T.e₂) (he _ T.Yp T.e₃) (he _ (T.dp.trans T.dO) T.e₄)
    T.iY T.YO]
  ring

end Physical

end
end SPR.N8.Grid33
