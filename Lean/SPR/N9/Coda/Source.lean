import SPR.N9.Coda.Price
import SPR.N9.Coda.Lower
import SPR.N9.Wide.Window

/-!
# One gain for both arms of the nonic chart
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
namespace Frame

variable (L : Frame)

theorem refined : L.layout.low L.a < L.layout.low L.w := by
  have h : L.F₁.eval L.w < 0 :=
    L.ok.second false true (L.layout.re.trans L.layout.ew) L.layout.wf
  have hw : L.E.eval L.w < -L.F.eval L.w := by
    rw [E,Data.W,eval_sub]
    linarith only [h]
  apply lt_of_mul_lt_mul_left _ (L.ok.top false false).le
  rw [← L.raw_low,← L.raw_low]
  exact L.lift_a.trans ((L.ok.width_mono false L.low.pos L.layout.aw.le).trans_lt hw)

variable (A : L.Form) (hr : 2*A.J.m*L.h*L.j < A.J.p*(L.h+L.j))

/-- The same pair as in the late peak. There is no assumption on a+b. -/
def stage : Wide.Stage :=
  ⟨⟨L.layout,L.price,L.yh⟩,L.z,A.J,L.o,A.Λ,L.lz,L.nz,L.lp.trans L.po,hr,L.refined,A.lp⟩

theorem factor (t : ℝ) : L.Q.eval t = L.scale * (L.stage A hr).S t := by
  rw [A.val,L.leading]
  change _ = L.scale * (((t - L.x) * (t - L.y)) ^ 2 * ((t - L.τ) ^ 2*
    (A.J.val t * (L.gain * L.H.coeff 4 * (t + A.Λ)))))
  have hh : L.scale * L.gain = L.Y.coeff 4 := mul_div_cancel₀ _ L.sp.ne'
  linear_combination -((t - L.x) * (t - L.y) * (t - L.τ)) ^ 2*
    A.J.val t * L.H.coeff 4 * (t + A.Λ) * hh

theorem scale_gain : L.scale * L.gain = L.Y.coeff 4 := mul_div_cancel₀ _ L.sp.ne'
theorem fee_pos : 0 < L.F₁.coeff 4 := L.ok.top _ _

theorem upper (t : ℝ) :
    L.P.eval t * L.F₁.eval t = L.scale * (L.stage A hr).P.E t := by
  rw [L.ok.weak_eval,L.ok.edge_eval]
  change L.P.coeff 4 * ((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l))*
    (L.F₁.coeff 4 * ((t - L.ρ) * (t - L.π) * (t - L.γ) * (t - L.δ))) =
    L.scale * ((t - L.r) * (L.s - t) * (L.h - t) * (L.l - t) *
      (L.π - t) * (L.γ - t) * (L.δ - t) * (t - L.ρ))
  unfold scale
  ring

theorem odd_corner (t : ℝ) : t * L.Y.eval t * L.H.eval t =
    -(L.scale * (L.stage A hr).T t * (L.stage A hr).H t) := by
  rw [L.ok.weak_eval,L.ok.edge_eval]
  change t * (L.Y.coeff 4 * ((t - L.c) * (t - L.d) * (t - L.j) * (t - L.z)))*
    (L.H.coeff 4 * ((t - L.η) * (t - L.B) * (t - L.N) * (t - L.o))) =
    -(L.scale * (t * (L.d - t) * (L.j - t) * (t - L.c) * (L.z - t))*
      (L.gain * L.H.coeff 4 * (L.B - t) * (L.N - t) * (L.η - t) * (L.o - t)))
  rw [← L.scale_gain]
  ring

theorem even (t : ℝ) :
    L.P.eval t * L.E.eval t = L.scale * ((L.stage A hr).X t * (L.E.eval t / L.F₁.coeff 4)) := by
  rw [L.ok.weak_eval]
  change L.P.coeff 4 * ((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l)) * L.E.eval t =
    L.scale * ((L.r - t) * (L.s - t) * (L.h - t) * (L.l - t) * (L.E.eval t / L.F₁.coeff 4))
  have hp := L.fee_pos
  unfold scale
  field_simp
  ring

theorem odd (t : ℝ) :
    t * L.Y.eval t * L.V.eval t = -(L.scale * (L.stage A hr).T t * (L.gain * L.V.eval t)) := by
  rw [L.ok.weak_eval]
  change t * (L.Y.coeff 4 * ((t - L.c) * (t - L.d) * (t - L.j) * (t - L.z))) * L.V.eval t =
    -(L.scale * (t * (L.d - t) * (L.j - t) * (t - L.c) * (L.z - t)) * (L.gain * L.V.eval t))
  rw [← L.scale_gain]
  ring

theorem early_q10 (t : ℝ) :
    (L.D.Q true false).eval t =
    L.scale * ((L.stage A hr).P.E t - (L.stage A hr).T t * (L.stage A hr).H t) := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,L.upper A hr,L.odd_corner A hr]
  ring

theorem early_q11 (t : ℝ) :
    (L.D.Q true true).eval t =
    L.scale * ((L.stage A hr).P.E t - (L.stage A hr).T t * ((L.stage A hr).H t + L.gain * L.V.eval t)) := by
  have he : (L.D.Q true true).eval t =
      (L.D.Q true false).eval t + t * L.Y.eval t * L.V.eval t := by
    simp only [Data.Q,V,Y,Data.W,eval_add,eval_mul,eval_sub,eval_X]
    ring
  rw [he,L.early_q10 A hr,L.odd A hr]
  ring

theorem early_q01 (t : ℝ) :
    (L.D.Q false true).eval t =
    L.scale * ((L.stage A hr).S t - (L.stage A hr).T t * (L.gain * L.V.eval t)) := by
  have he : (L.D.Q false true).eval t = L.Q.eval t + t * L.Y.eval t * L.V.eval t := by
    simp only [Data.Q,Q,V,Y,Data.W,eval_add,eval_mul,eval_sub,eval_X]
    ring
  rw [he,L.factor A hr,L.odd A hr]
  ring

theorem identity (t : ℝ) :
    (L.stage A hr).S t + (L.stage A hr).X t * (L.E.eval t / L.F₁.coeff 4) =
      (L.stage A hr).P.E t - (L.stage A hr).T t * (L.stage A hr).H t := by
  have he : (L.D.Q true false).eval t = L.Q.eval t + L.P.eval t * L.E.eval t := by
    simp only [Data.Q,Q,E,P,Data.W,eval_add,eval_mul,eval_sub]
    ring
  apply mul_left_cancel₀ L.sp.ne'
  rw [mul_add,← L.factor A hr,← L.even A hr,← L.early_q10 A hr,he]

theorem rising : 0 ≤ L.V.derivative.eval L.w := by
  rw [eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_derivative]
  exact mul_nonneg (mul_nonneg (L.ok.widths true _) (by positivity))
    (pow_nonneg L.middle.pos.le _)

def source : (L.stage A hr).Source := by
  refine ⟨fun t => L.E.eval t / L.F₁.coeff 4,fun t => L.gain * L.V.eval t,
    L.gain * L.V.derivative.eval L.w,(L.V.hasDerivAt L.w).const_mul _,
    mul_nonneg L.gp.le L.rising,?_,?_,?_,L.identity A hr,?_,?_,?_,?_,?_⟩
  · exact L.E.differentiable.div_const _
  · intro x y hx hy
    exact div_le_div_of_nonneg_right (L.ok.width_mono false hx hy) L.fee_pos.le
  · intro x y hx hy
    exact mul_le_mul_of_nonneg_left (L.ok.width_mono true hx hy) L.gp.le
  · intro t ht
    have he := (L.ok.sheet false true).nonneg t ht.le
    rw [L.early_q01 A hr] at he
    exact nonneg_of_mul_nonneg_right he L.sp
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((L.early_q10 A hr L.a).symm.trans
      (L.low.zero true false (by decide) (by decide)))).resolve_left L.sp.ne'
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((L.early_q10 A hr L.b).symm.trans
      (L.high.zero true false (by decide) (by decide)))).resolve_left L.sp.ne'
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((L.early_q11 A hr L.w).symm.trans
      (L.middle.zero true true (by decide) (by decide)))).resolve_left L.sp.ne'
  · intro t ht
    have he := (L.ok.sheet true true).nonneg t ht.le
    rw [L.early_q11 A hr] at he
    exact nonneg_of_mul_nonneg_right he L.sp

theorem tests : Wide.Tests (L.stage A hr).G (L.stage A hr).Q.σ :=
  (L.stage A hr).tests (L.source A hr)
end Frame

end
end SPR.N9.Coda
