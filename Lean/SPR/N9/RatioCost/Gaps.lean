import SPR.N9.RatioCost.Fourth

/-!
# The fourth contact in descending distances
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

abbrev V := L.Y L.v
def beta := -L.Y L.r
def offset := -L.Y 0
def gapV (x : ℝ) := |L.V - L.Y x|

theorem yv : 0 < L.V := L.rising_Y L.av
theorem V1 : L.V < 1 := (L.descending L.aA L.Av).trans_eq L.unit
theorem DV : L.D₀ < L.V := L.descending L.av L.vd
theorem offset_eq : L.offset = L.span / L.a := by
  simp only [offset,Y,zero_sub,div_neg_eq_neg_div,neg_neg,span]
theorem offset_pos : 0 < L.offset := L.offset_eq.symm ▸ div_pos L.span_pos L.ap
theorem beta_gt : L.offset < L.beta := by
  rw [offset_eq,beta,Y,← div_neg_eq_neg_div,neg_sub]
  exact div_lt_div_of_pos_left L.span_pos (sub_pos.mpr L.ra) (sub_lt_self L.a L.rp)

theorem gapV_eq {x : ℝ} (ha : L.a ≠ x) (hv : L.v ≠ x) :
    L.gapV x = L.V * Real.exp (L.stepV x) := by
  have h : L.V - L.Y x = L.V * ((L.v - x) / (L.a - x)) := by
    have ha' := sub_ne_zero.mpr ha
    have hx := sub_ne_zero.mpr ha.symm
    have hp := sub_pos.mpr L.av
    unfold V Y
    field_simp
    ring
  rw [gapV,h,abs_mul,abs_of_pos L.yv,abs_div,stepV,step,changeLog,
    Real.exp_sub,← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr hv)),
    ← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr ha))]

theorem pastV {x : ℝ} (hx : x < L.a) : L.gapV x = L.V - L.Y x := by
  have hn : L.Y x < 0 := div_neg_of_pos_of_neg L.span_pos (sub_neg.mpr hx)
  exact abs_of_pos (sub_pos.mpr (hn.trans L.yv))

theorem upperV {x : ℝ} (hx : L.v < x) : L.gapV x = L.V - L.Y x :=
  abs_of_pos (sub_pos.mpr (L.descending L.av hx))

theorem lowerV {x : ℝ} (ha : L.a < x) (hx : x < L.v) : L.gapV x = L.Y x - L.V := by
  rw [gapV,abs_sub_comm,abs_of_pos (sub_pos.mpr (L.descending ha hx))]

theorem rawV :
    L.V ^ 3 * L.gapV L.r * L.gapV L.s * L.gapV L.h * L.gapV L.B * L.due * L.H.eval L.a <
    L.gapV 0 * L.gapV L.c * L.gapV L.d * L.gapV L.Z ^ 2 * L.gapV L.ξ * L.gapV L.A *
      L.H₁.eval L.a * L.bill.m := by
  have h := Real.exp_lt_exp.mpr L.cheapV
  simp only [two_mul,Real.exp_add,Real.exp_log L.H₀p,Real.exp_log L.H₁p,
    Real.exp_log L.due_pos,Real.exp_log L.bill.pos] at h
  have hx := L.ξA.trans L.Av
  rw [L.gapV_eq L.ra.ne' (L.ra.trans L.av).ne',L.gapV_eq (L.ab.trans L.bs).ne L.sv.ne',
    L.gapV_eq L.aH.ne L.vh.ne,L.gapV_eq L.aB.ne L.vB.ne,
    L.gapV_eq L.ap.ne' L.late.pos.ne',L.gapV_eq L.ac.ne L.cv.ne',
    L.gapV_eq (L.av.trans L.vd).ne L.vd.ne,L.gapV_eq (L.av.trans L.vZ).ne L.vZ.ne,
    L.gapV_eq L.aξ.ne hx.ne',L.gapV_eq L.aA.ne L.Av.ne']
  linarith only [mul_lt_mul_of_pos_left h (pow_pos L.yv 7)]

end
end SPR.N9.Bend.Fan
