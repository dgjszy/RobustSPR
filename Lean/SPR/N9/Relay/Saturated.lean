import SPR.N9.Relay.Rows
import SPR.N9.Relay.Fit
import SPR.N9.Relay.Index

/-!
# The exact leading and low terms of both original corner spectra
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def P := T.D.Q true false
def Q := T.D.Q false true
def m := T.r * T.P.coeff 9 * (Relay.W T.a T.b T.w T.y)^2
def n' := T.r * T.Q.coeff 9 * (Relay.W T.u T.v T.p T.q)^2

theorem right_form :
    ∃ f : ℝ[X], T.Q = (quad T.u T.v T.p T.q) ^ 2 * f ∧
      f.natDegree ≤ 1 ∧ T.Q.coeff 9 = f.coeff 1 :=
  regular (T.ok.sheet false true) T.up T.uv (T.vw.trans (T.wy.trans T.yp)) T.pq
    (T.first3.zero false true (by decide) (by decide))
    (T.F.end3.zero false true (by decide) (by decide))
    (T.first7.zero false true (by decide) (by decide))
    (T.F.far.zero false true (by decide) (by decide))

theorem right_fit : Fit T.Q T.r T.n' T.cells.earlySum T.cells.early T.cells.earlyProd := by
  obtain ⟨f,he,hf,ht⟩ := T.right_form
  exact apply_fit T.up T.vp T.pp T.qp he hf ht T.r

theorem left_fit : Fit T.P T.r T.m T.cells.lateSum T.cells.late T.cells.lateProd := by
  obtain ⟨f,he,hf,ht⟩ := regular (T.ok.sheet true false)
    T.ap T.ab (T.bu.trans (T.uv.trans T.vw)) T.wy
    (T.F.ear.zero true false (by decide) (by decide))
    (T.last1.zero true false (by decide) (by decide))
    (T.F.start5.zero true false (by decide) (by decide))
    (T.last5.zero true false (by decide) (by decide))
  exact apply_fit T.ap T.bp T.wp T.yp' he hf ht T.r

theorem lead (u v : Bool) :
    (T.D.Q u v).coeff 9 = (T.D.P true).coeff 4 * (T.D.A true v).coeff 4 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (T.ok.deg false) (T.ok.edge false u))
  rw [Normal.Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4+4 < 9)),
    zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (T.ok.deg true)
      (T.ok.edge true v)]

theorem qtop : 0 < T.Q.coeff 9 := by
  rw [Q,T.lead]
  exact mul_pos (T.ok.lead _) (T.ok.top _ _)

theorem qzero : 0 < T.Q.eval 0 := by
  simp only [Q,Normal.Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
  exact mul_pos (T.ok.start _) (T.ok.initial _ _)

theorem fees : T.m * T.cells.lateProd ^ 2 ≤ T.n' * T.cells.earlyProd ^ 2 := by
  rw [T.right_fit.high,T.left_fit.high,P,Q,T.lead,T.lead]
  have hh := T.ok.widths true 4
  rw [Normal.Data.W,coeff_sub] at hh
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_nonneg.mp hh)
    (T.ok.lead true).le) (pow_pos T.rp _).le

theorem npos : 0 < T.n' := mul_pos (mul_pos T.rp T.qtop)
  (sq_pos_of_pos (mul_pos (mul_pos (mul_pos T.up T.vp) T.pp) T.qp))

end Rows

end
end SPR.N9.Relay

