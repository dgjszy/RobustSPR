import SPR.N9.Span.Cross
import SPR.N9.Tilt.LogJet

/-!
# Two derivatives of the same difference, with no factor t
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem y_pos : 0 < L.Q.eval L.y := by
  have he := L.last.zero true true (by decide) (by decide)
  change L.R.eval L.y = 0 at he
  rw [← L.R_eq,eval_sub,sub_eq_zero] at he
  rw [he,eval_mul,eval_mul,eval_C]
  exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) (L.last.sign false))
    (L.valid.pos false _ L.last.pos)

open Tilt



theorem odd_jet {x : ℝ} (hc : x ≠ L.c) (hd : x ≠ L.d) (hj : x ≠ L.j) :
    Jet (L.D.P false) x (1 / (x - L.c) + 1 / (x - L.d) + 1 / (x - L.j)) := by
  have h := (Jet.const x L.cubic_pos.ne').mul (((Jet.line hc).mul (Jet.line hd)).mul (Jet.line hj))
  rw [zero_add] at h
  rw [L.valid.lo_factor]
  exact h

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem log_joint {x : ℝ} (hx : 0 < x) (hz : L.R.eval x = 0) (hp : 0 < L.Q.eval x)
    (hc : x ≠ L.c) (hd : x ≠ L.d) (hj : x ≠ L.j)
    (hu : x ≠ L.u) (hv : x ≠ L.v) :
    2 * (1 / (x - L.u) + 1 / (x - L.v)) + p.derivative.eval x / p.eval x =
    (1 / (x - L.c) + 1 / (x - L.d) + 1 / (x - L.j)) +
      L.W.derivative.eval x / L.W.eval x := by
  have hq := ((Jet.line hu).mul (Jet.line hv)).square.mul (Jet.self (h.pos hp).ne')
  rw [← h.factor] at hq
  have hr := ((Jet.const x (by norm_num : (-1 : ℝ) ≠ 0)).mul (L.odd_jet hc hd hj)).mul
    (Jet.self (L.valid.pos false _ hx).ne')
  have hs : Sheet L.R 8 := L.valid.sheet true true
  rw [← L.R_eq] at hs
  rw [zero_add] at hr
  exact hq.contact hr hs hx
    (by rw [L.R_eq]; exact hz)

end Residual


end
end SPR.N9.Span.Layout

