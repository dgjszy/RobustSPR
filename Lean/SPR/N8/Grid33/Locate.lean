import SPR.N8.Grid33.Regions
import SPR.N8.Grid33.AllRoots
import SPR.N8.Grid33.Rows

/-!
# Reading the position from an axis sign
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Roots

variable {K : Box 8} {u : Shift.Run K} (T : Roots u)

variable {t : ℝ}

theorem weakENeg (hc : pair u.cuts) (h : u.P.eval t < 0) :
    (T.r < t ∧ t < T.s) ∨ (T.h < t ∧ t < T.l) := by
  rw [T.even] at h
  exact fourNeg T.rs T.sh T.hl
    (neg_of_mul_neg_right h (ends hc).2.le)

theorem weakEPos (hc : pair u.cuts) (h : 0 < u.P.eval t) :
    t < T.r ∨ (T.s < t ∧ t < T.h) ∨ T.l < t := by
  rw [T.even] at h
  exact fourPos T.rs T.sh
    (pos_of_mul_pos_right h (ends hc).2.le)

theorem weakHNeg (h : u.Q.eval t < 0) :
    (T.c < t ∧ t < T.d) ∨ T.j < t := by
  rw [T.odd.2] at h
  exact threeNeg T.cd
    (neg_of_mul_neg_right h T.odd.1.le)

theorem weakHPos (h : 0 < u.Q.eval t) :
    t < T.c ∨ (T.d < t ∧ t < T.j) := by
  rw [T.odd.2] at h
  exact threePos T.cd T.dj
    (pos_of_mul_pos_right h T.odd.1.le)

theorem upperNeg (h : u.F.eval t < 0) :
    (T.ρ < t ∧ t < T.π) ∨ (T.γ < t ∧ t < T.δ) := by
  rw [T.atUpper] at h
  exact fourNeg T.rπ T.pg T.gd
    h

theorem upperPos (h : 0 < u.F.eval t) :
    t < T.ρ ∨ (T.π < t ∧ t < T.γ) ∨ T.δ < t := by
  rw [T.atUpper] at h
  exact fourPos T.rπ T.pg
    h

theorem lowerNeg (h : (Shift.quotient u.base.stable).eval t < 0) :
    t < T.i ∨ (T.Y < t ∧ t < T.O) := by
  rw [T.atDivided,neg_mul,neg_mul] at h
  exact threePos T.iY T.YO
    (neg_neg_iff_pos.mp h)

theorem lowerPos (h : 0 < (Shift.quotient u.base.stable).eval t) :
    (T.i < t ∧ t < T.Y) ∨ T.O < t := by
  rw [T.atDivided,neg_mul,neg_mul] at h
  exact threeNeg T.iY
    (neg_pos.mp h)

theorem minusNeg (h : (u.H false).eval t < 0) :
    (T.η < t ∧ t < T.k) ∨ T.n < t := by
  rw [T.atMinus.2] at h
  exact threeNeg (T.ei.trans T.ik)
    (neg_of_mul_neg_right h T.atMinus.1.le)

theorem minusPos (h : 0 < (u.H false).eval t) :
    t < T.η ∨ (T.k < t ∧ t < T.n) := by
  rw [T.atMinus.2] at h
  exact threePos (T.ei.trans T.ik) T.kn
    (pos_of_mul_pos_right h T.atMinus.1.le)

theorem plusNeg (h : (u.H true).eval t < 0) :
    (T.ξ < t ∧ t < T.A) ∨ T.N < t := by
  rw [T.atPlus.2] at h
  exact threeNeg (T.xi.trans T.iA)
    (neg_of_mul_neg_right h T.atPlus.1.le)

theorem plusPos (h : 0 < (u.H true).eval t) :
    t < T.ξ ∨ (T.A < t ∧ t < T.N) := by
  rw [T.atPlus.2] at h
  exact threePos (T.xi.trans T.iA) T.AN
    (pos_of_mul_pos_right h T.atPlus.1.le)

end Roots

end
end SPR.N8.Grid33
