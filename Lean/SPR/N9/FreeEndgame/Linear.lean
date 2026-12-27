import SPR.N9.FreeEndgame.Ninth

/-!
# The original line and all three candidate breakpoints
-/

noncomputable section
namespace SPR.N9.FreeEndgame
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}
variable {l : Lines} {ra rl : ℕ}

theorem ordinary (r : First f t) (u : Second p t) (n : Ninth p l t) (hp : 0 < val p.s) :
    t.burden < roof (val p.s) (val l.Y) (val (l.H - f.t)) t.C :=
  t.sixth_div.trans_le (roof_order t.Cp.le u.s t.line_positive.le (n.Y hp)
    (nn _) (diff_upper n.height r.t0))

theorem pass_at {i : ℕ}
    (h : bill y l (val i) < roof (val p.s) (val l.Y) (val (l.H - f.t)) (val i)) :
    passAt f p y l i = true :=
  strict (rounded.trans_lt h) (line_roof f p l i)

theorem pass_lines (h : Fits v t) (r : First f t) (u : Second p t)
    (w : Fifth y t) (n : Ninth p l t) : passLines v f p y l = true := by
  simp only [passLines,Bool.or_eq_true,or_assoc]
  rcases eq_zero_or_pos p.s with hz|hz
  · exact Or.inl (by simp [hz])
  right
  have hx := (bill_le n.due n.charge n.X w.V w.theta).trans_lt
    (ordinary r u n (positive.mpr hz))
  exact (piece (lowC h r) (highC t) hx).imp pass_at (Or.imp pass_at pass_at)

theorem full_limit (h : Fits v t) (r : First f t) (u : Second p t) (n : Ninth p l t)
    (hp : 0 < val p.s) :
    t.burden < val (hi (line f p l (f.m + v.b)) (line f p l scale)) := by
  rcases top (lowC h r) (highC t) (ordinary r u n hp) with hh|hh
  · exact hh.trans_le ((line_roof f p l _).trans (hi_left _ _))
  · exact hh.trans_le ((line_roof f p l _).trans (hi_right _ _))


end SPR.N9.FreeEndgame
end
