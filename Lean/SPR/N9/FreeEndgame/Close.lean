import SPR.N9.FreeEndgame.Linear
import SPR.N9.FreeEndgame.Scaled

/-!
# The second update of the retained fraction stays above its true value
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

theorem upper_r (h : Fits v t) (r : First f t) (u : Second p t) (w : Fifth y t)
    (n : Ninth p l t) (ht : t.R ≤ val ra) :
    t.r ≤ val (FreeCalc.ceiling v f p y l ra) := by
  unfold FreeCalc.ceiling
  split
  · exact h.rh
  rename_i hz
  have hp := positive.mpr (Nat.pos_of_ne_zero (by simpa using hz : p.s ≠ 0))
  have hh := prod_lower (prod_lower w.kp (w.V.trans (bonus_ge t))) (tilt_gap r ht)
  exact upper_lo h.rh (limit_use r.W (first_charge w.bp r) hh (full_limit h r u n hp))

theorem upper_unit (f : FreeCalc.Range) (p : Gaps) (y : Prices) (l : Lines) (ra : ℕ)
    (h : Fits v t) : val (FreeCalc.ceiling v f p y l ra) ≤ 1 := by
  unfold FreeCalc.ceiling
  split
  · exact h.rhu
  exact (SingleEnclosure.left _ _).trans h.rhu


end SPR.N9.FreeEndgame
end
