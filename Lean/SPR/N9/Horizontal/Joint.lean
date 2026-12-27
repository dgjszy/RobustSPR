import SPR.N9.Horizontal.OddGate
import SPR.N9.Horizontal.Slope
import SPR.N9.Tilt.LogJet
import SPR.N9.Tilt.Outer

/-!
# The true logarithmic derivatives at the first and last cuts
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)


open Tilt

theorem W_degree : L.W.natDegree ≤ 4 :=
  (natDegree_sub_le _ _).trans (max_le (L.valid.edge true true) (L.valid.edge true false))

theorem cz₅ : L.j < L.z := L.jl.trans L.lz
theorem cy₅ : L.c < L.y := L.cx₅.trans L.xy₅
theorem dy₅ : L.d < L.y := L.dh.trans (L.hx.trans L.xy₅)
theorem ay₅ : L.a < L.y := L.ac.trans L.cy₅

theorem R_eq : L.Q - X * L.D.P true * L.W = L.R := by
  unfold R Q W Data.Q Data.W
  ring

theorem whole : 0 < L.Q.eval 0 := by
  simp only [Q,Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
  exact mul_pos (L.valid.start false) (L.valid.initial false true)

theorem y_pos : 0 < L.Q.eval L.y := by
  have he := L.last.zero true false (by decide) (by decide)
  change L.R.eval L.y = 0 at he
  rw [← L.R_eq,eval_sub,sub_eq_zero] at he
  rw [he,eval_mul,eval_mul,eval_X]
  exact mul_pos (mul_pos L.last.pos (L.last.sign true)) (L.valid.pos true _ L.last.pos)

theorem odd_jet {x : ℝ} (hc : x ≠ L.c) (hd : x ≠ L.d) (hj : x ≠ L.j) (hz : x ≠ L.z) :
    Jet (L.D.P true) x (1 / (x - L.c) + 1 / (x - L.d) + 1 / (x - L.j) + 1 / (x - L.z)) := by
  have he := Shift.factor (L.valid.w_order true).injective (L.valid.deg true)
    (L.valid.w_zero true)
  rw [SPR.General.RadiusBound.nodeProduct,Fin.prod_univ_four] at he
  have h := (Jet.const x (L.valid.lead true).ne').mul
    ((((Jet.line hc).mul (Jet.line hd)).mul (Jet.line hj)).mul (Jet.line hz))
  rw [zero_add] at h
  rw [he]
  exact h

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem split : Nonempty (Tilt.Split p) :=
  exists_split h.sheet (h.coefficients.1.trans_gt L.q_pos) (h.pos L.whole)

theorem log_joint {x : ℝ} (hx : 0 < x) (hz : L.R.eval x = 0) (hp : 0 < L.Q.eval x)
    (hc : x ≠ L.c) (hd : x ≠ L.d) (hj : x ≠ L.j) (hz' : x ≠ L.z)
    (hu : x ≠ L.u) (hv : x ≠ L.v) :
    2 * (1 / (x - L.u) + 1 / (x - L.v)) + p.derivative.eval x / p.eval x =
    1 / x + (1 / (x - L.c) + 1 / (x - L.d) + 1 / (x - L.j) + 1 / (x - L.z)) +
      L.W.derivative.eval x / L.W.eval x := by
  have hq := ((Jet.line hu).mul (Jet.line hv)).square.mul (Jet.self (h.pos hp).ne')
  rw [← h.factor] at hq
  have hr := ((Jet.at_X hx).mul (L.odd_jet hc hd hj hz')).mul
    (Jet.self (L.valid.pos true _ hx).ne')
  have hs : Sheet L.R 9 := L.valid.sheet true false
  rw [← L.R_eq] at hs
  exact hq.contact hr hs hx
    (by rw [L.R_eq]; exact hz)

end Residual


end
end SPR.N9.Crown.Layout


