import SPR.N9.FreeEndgame.Ninth

/-!
# The scaled test does not divide by the lower bound on S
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

theorem scaled_at (h : Fits v t) (r : First f t) (u : Second p t) (n : Ninth p l t) :
    t.S * t.burden <
      roof (val p.s) (val l.YS) (val v.S * val (l.H - f.t)) t.C := by
  have hp := sub_pos.mpr (t.to_one.trans t.lo)
  refine t.sixth.trans_le ?_
  rw [mul_assoc t.C t.S]
  exact roof_order t.Cp.le u.s t.line_positive.le n.YS (nn _)
    (mul_le_mul h.S (diff_upper n.height r.t0) hp.le (nn _))

theorem pass_scaled (h : Fits v t) (r : First f t) (u : Second p t) (w : Fifth y t)
    (n : Ninth p l t) : passScaled v f p y l = true := by
  have hx := (scaled_due u n.due n.charge w.Vs).trans_lt (scaled_at h r u n)
  unfold passScaled
  rw [Nat.blt_eq,← Dyadic.lt]
  rcases top (lowC h r) (highC t) hx with hh|hh
  · exact hh.trans_le ((scaled_roof v f p l _).trans (hi_left _ _))
  · exact hh.trans_le ((scaled_roof v f p l _).trans (hi_right _ _))


end SPR.N9.FreeEndgame
end
