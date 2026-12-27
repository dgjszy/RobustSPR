import SPR.N9.FourValues.Pin

/-!
# The diagonal of the true divided-difference kernel

The quotient rule at a live pin is used in a form with no divisions by
derivatives. Nonnegativity of its original spectrum on the half-line suffices.
-/
namespace SPR.N9.FourValues
noncomputable section
open Shift Polynomial Filter Set SPR.General.RadiusBound SixValues
open scoped Topology

variable {D : Data} {r : ℕ} {p : Bool}

def wr (f g : ℝ[X]) (t : ℝ) :=
  f.derivative.eval t * g.eval t - f.eval t * g.derivative.eval t

/-- This identity also holds at all roots of the denominator. -/
theorem diagonal_kernel {n : ℕ} (z : Fin n → ℝ) (V : ℝ[X])
    (hz : Function.Injective z) (hv : V.natDegree < n) (t : ℝ) :
    wr (nodeProduct z) V t = kernel z V t t := by
  let G := ∑ i, C (weight z V i * (nodeOmit z i).eval t) * nodeOmit z i
  have hg (u : ℝ) : G.eval u = kernel z V t u := by
    simp only [G,kernel,eval_finsetSum,eval_mul,eval_C]
  have h : C (V.eval t)*nodeProduct z - V*C ((nodeProduct z).eval t) = (X-C t)*G := by
    apply Polynomial.funext
    intro u
    simp only [eval_sub,eval_mul,eval_C,eval_X,hg]
    exact bezout z V hz hv t u
  have he := congrArg (fun f : ℝ[X] => f.derivative.eval t) h
  simp only [derivative_sub,derivative_mul,derivative_C,derivative_X,
    eval_add,eval_sub,eval_mul,eval_zero,eval_one,eval_C,eval_X,hg] at he
  unfold wr
  linear_combination he

theorem flat (h : D.Valid) (a : Pin D r p) :
    (D.Q (choice false r) (choice true r)).derivative.eval a.t = 0 := by
  let f := D.Q (choice false r) (choice true r)
  have hm : IsLocalMin (fun t => f.eval t) a.t := by
    filter_upwards [Ioi_mem_nhds a.pos] with t ht
    rw [show f.eval a.t = 0 from a.zero _ _ rfl rfl]
    exact (h.sheet _ _).nonneg t (le_of_lt ht)
  exact hm.hasDerivAt_eq_zero (f.hasDerivAt a.t)

theorem tangent {X V H F : ℝ[X]} {t : ℝ}
    (hz : (V * H + X * F).eval t = 0) (hf : (V * H + X * F).derivative.eval t = 0) :
    X.eval t ^ 2 * wr F H t = H.eval t ^ 2 * wr X V t := by
  simp only [derivative_add,derivative_mul,eval_add,eval_mul] at hz hf
  unfold wr
  linear_combination (X.eval t*H.eval t)*hf -
    (X.derivative.eval t*H.eval t + X.eval t*H.derivative.eval t)*hz

def speed (a : Pin D r p) :=
  wr (D.A true (choice true r)) (D.A false (choice false r)) a.t /
    (D.A false (choice false r)).eval a.t ^ 2

theorem diagonal (h : D.Valid) (a : Pin D r p) :
    Xval D a.t * speed a * Xval D a.t =
      (D.P true).coeff 4 * kernel (roots D) (D.P false) a.t a.t := by
  have he := tangent (X := D.P true) (V := D.P false)
    (H := D.A false (choice false r)) (F := D.A true (choice true r))
    (t := a.t) (a.zero _ _ rfl rfl) (flat h a)
  have hx : D.P true = C ((D.P true).coeff 4) * nodeProduct (roots D) := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,eval_C]
    exact factor_X h z
  have hw : wr (D.P true) (D.P false) a.t =
      (D.P true).coeff 4 * wr (nodeProduct (roots D)) (D.P false) a.t := by
    conv => lhs; rw [hx]
    simp only [wr,derivative_mul,derivative_C,eval_add,eval_mul,eval_zero,eval_C]
    ring
  rw [hw,diagonal_kernel (roots D) (D.P false) h.hi_order.injective
    (h.lo.trans_lt (by decide : 3 < 4))] at he
  rw [speed,Xval,← mul_div_assoc,div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero 2 (a.ne h false _ rfl))]
  linear_combination he

end
end SPR.N9.FourValues
