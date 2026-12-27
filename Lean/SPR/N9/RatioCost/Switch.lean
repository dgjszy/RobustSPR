import SPR.N9.RatioCost.Bill

/-!
# The true fourth reading with a change of both edges
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem av : L.a < L.v := L.aA.trans L.Av
theorem vB : L.v < L.B := L.vd.trans (L.df.trans L.fB)
theorem vh : L.v < L.h := L.vB.trans (L.Bg.trans L.gh)
theorem vN : L.v < L.N := L.late.before true true 2 (by decide) (by decide)
theorem Nn : L.N < L.n := L.Nδ.trans L.δn
theorem vn : L.v < L.n := L.vN.trans L.Nn
theorem sv : L.s < L.v := L.late.left 3 (by decide) (by decide)
theorem cv : L.c < L.v := L.late.left 2 (by decide) (by decide)
theorem vZ : L.v < L.Z := L.vh.trans L.hZ
theorem vF : 0 < L.F.eval L.v :=
  L.ok.third false false (L.iA.trans L.Av) L.vK

abbrev stepV := step L.a L.v

theorem switchV :
    growth L.a L.v L.X + changeLog (L.F₁.eval L.a) (L.F.eval L.v) + Real.log (L.H.eval L.a) =
    L.stepV 0 + growth L.a L.v L.C + growth L.a L.v L.H₁ + Real.log (L.H₁.eval L.a) := by
  have hx := (L.left.sign false).ne
  have hy := (L.late.sign false).ne
  have hc := (L.left.sign true).ne
  have hd := (L.late.sign true).ne
  have ha : L.X.eval L.a * L.F₁.eval L.a = -(L.a * L.C.eval L.a * L.H.eval L.a) := by
    simpa only [eval_mul,eval_X] using L.left.balance_row true false (by decide) (by decide)
  have hv : L.X.eval L.v * L.F.eval L.v = -(L.v * L.C.eval L.v * L.H₁.eval L.v) := by
    simpa only [eval_mul,eval_X] using L.late.balance_row false true (by decide) (by decide)
  have he := change_mul hx hy L.aF.ne' L.vF.ne'
  change changeLog (L.X.eval L.a * L.F₁.eval L.a) (L.X.eval L.v * L.F.eval L.v) =
    growth L.a L.v L.X + changeLog (L.F₁.eval L.a) (L.F.eval L.v) at he
  rw [← he,ha,hv,change_neg,
    change_mul (mul_ne_zero L.ap.ne' hc) (mul_ne_zero L.late.pos.ne' hd) L.H₀p.ne'
      (L.late.ne L.ok true true (by decide)),change_mul L.ap.ne' L.late.pos.ne' hc hd]
  simp only [growth,stepV,step,sub_zero,changeLog]
  ring

theorem log_M :
    changeLog (L.M L.a) (L.M L.v) = L.stepV L.k + L.stepV L.n := by
  have hk : 0 < L.κ := L.ok.top _ _
  rw [M,M,change_mul (mul_pos hk (sub_pos.mpr L.aK)).ne'
    (mul_pos hk (sub_pos.mpr L.vK)).ne' (sub_pos.mpr L.aN₄).ne' (sub_pos.mpr L.vn).ne',
    change_mul hk.ne' hk.ne' (sub_pos.mpr L.aK).ne' (sub_pos.mpr L.vK).ne',
    ← neg_sub L.a L.n,← neg_sub L.v L.n,← neg_sub L.a L.k,← neg_sub L.v L.k,
    change_neg,change_neg]
  simp only [stepV,step,changeLog,sub_self,zero_add]

theorem log_bill :
    L.stepV L.k + L.stepV L.n + Real.log L.due <
      changeLog (L.F₁.eval L.a) (L.F.eval L.v) + Real.log L.bill.m := by
  have h := Real.log_lt_log
    (mul_pos (mul_pos L.aF L.due_pos) (L.M_pos L.vK)) L.actual_bill
  rw [Real.log_mul (mul_pos L.aF L.due_pos).ne' (L.M_pos L.vK).ne',
    Real.log_mul L.aF.ne' L.due_pos.ne',
    Real.log_mul (mul_pos L.bill.pos L.vF).ne' (L.M_pos L.aK).ne',
    Real.log_mul L.bill.pos.ne' L.vF.ne'] at h
  rw [← L.log_M,changeLog,changeLog]
  linarith only [h]

end
end SPR.N9.Bend.Fan
