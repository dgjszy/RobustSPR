import SPR.N9.FreeReturn.Retain

/-!
# Recover both strict distance bounds and the contracted shift
-/

noncomputable section
namespace SPR.N9.FreeReturn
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
open FreeGradient
variable {H : ℕ} {c : Budget}
open FreeFees
variable {g : Advance}

structure Eighth (g : Advance) (t : FreeUnit.Chart) : Prop where
  total : val g.total ≤ t.total
  et : t.η + t.u ≤ val g.et
  u : t.u ≤ val g.u
  uu : val g.u ≤ 1
  A : t.a < val g.A
  Au : val g.A ≤ 3 / 4

theorem shift_update {x : ℕ} (d : Fourth j t) (q : Seventh c t)
    (hx : t.η + t.u ≤ val x) :
    t.u ≤ val (mulU (scale - c.err) (stop j.X c.err x)) := by
  have hp := (add_pos t.ηp t.up).le
  have hh : (t.η + t.u) * t.debit ≤ t.ξ := by linarith only [t.ηξ,t.shift_debit]
  have he := safe hx (hh.trans d.X) q.err hp
  exact t.shift_debit.le.trans (prod_upper (diff_upper unit.ge q.err) he hp)

theorem eighth (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (q : Seventh c t) : Eighth (advance v f p a j c) t := by
  have ht := lower_hi h.total (addL q.hc q.pr)
  have he := safe d.et (t.eta_total.le.trans b.rho) ht (add_pos t.ηp t.up).le
  refine ⟨ht,he,upper_lo d.u (shift_update d q he),(SingleEnclosure.left _ _).trans d.uu,
    lo_strict (lo_strict r.A (fifth_a r u d q)) ?_,?_⟩
  · exact restrict_a r (threshold h r q.hc d.mass)
  · exact (SingleEnclosure.left _ _).trans ((SingleEnclosure.left _ _).trans r.Au)


end SPR.N9.FreeReturn
end
