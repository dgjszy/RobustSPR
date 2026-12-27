import SPR.N8.Panels.Formulas
import SPR.N8.Envelope.Shape

/-!
# Strict comparison of the unscaled square roots
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

/-- All the sign hypotheses needed to take square roots and clear the
positive scales. They are proved from the scene in the application. -/
structure Regular (a : Shape) : Prop where
  ep : 0 < a.E
  dp : 0 < a.D
  dl : a.D < a.L
  up : 0 < a.U
  cp : 0 < a.C
  wp : 0 < a.W

namespace Regular

variable {a : Shape} (h : Regular a) (v : a.Feasible)
include h v

omit v in
theorem lp : 0 < a.L := h.dp.trans h.dl

theorem last : 0 < a.last := mul_pos (div_pos h.cp h.dp) (add_pos h.lp v.1)

theorem rhs : 0 < a.rhs :=
  div_pos (mul_pos (mul_pos v.2.2.2.1 v.1) (add_pos one_pos (div_pos h.lp h.up)))
    (sub_pos.mpr h.dl)

theorem strict : a.rhs + a.last + 2 * Real.sqrt (a.rhs * a.last) < a.lhs := by
  have he := v.2.2.2.2
  have hl : 0 < a.lhs := Real.sqrt_pos.mp (lt_of_le_of_lt (by positivity) he)
  have hh := pow_lt_pow_left₀ he (by positivity) (by decide : 2 ≠ 0)
  rw [add_sq, Real.sq_sqrt (h.rhs v).le, Real.sq_sqrt (h.last v).le, Real.sq_sqrt hl.le] at hh
  rw [Real.sqrt_mul (h.rhs v).le]
  linarith only [hh]

theorem excludes {r : Row ℝ} {q : ℝ} (hq : 0 < q)
    (hi : r.I = a.lhs * q) (hj : r.J = a.rhs * q) (hk : r.K = a.last * q)
    (hr : r.Good) : False := by
  unfold Row.Good at hr
  rw [hi, hj, hk, ← sub_mul, ← sub_mul] at hr
  have he := (hr.cancel hq).2.2
  linarith only [h.strict v, he]

end Regular

end
end SPR.N8.Comparison
