import SPR.N9.FreeEndgame.Close
import SPR.N9.FreeReturn.Update
import SPR.N9.FreeCalc.Checks

/-!
# A complete round of all conditional tests at arbitrary intermediate bounds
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
open FreeGradient
variable {H : ℕ} {c : Budget}
open FreeFees
variable {g : Advance}
open FreeReturn
variable {l : Lines} {ra rl : ℕ}

/-- The tail of an iteration is a conjunction of strict tests and another
call on a smaller state. No test gets to change the real witness. -/
theorem finish_round {n : ℕ} (h : Fits v t) (r : First f t) (u : Second p t)
    (b : Third a t) (d : Fourth j t) (w : Fifth y t) (q : Seventh c t)
    (e : Eighth g t) (o : Ninth p l t) (hr : t.R ≤ val ra) (hl : val rl < t.r)
    (ih : ∀ {v' : State}, Fits v' t → FreeCalc.iterate n v' = true) :
    (passBudget j c && Nat.blt rl v.rh && passScaled v f p y l &&
      passLines v f p y l && Nat.blt rl (FreeCalc.ceiling v f p y l ra) &&
      FreeCalc.iterate n (FreeCalc.next v f p a j c g rl (FreeCalc.ceiling v f p y l ra))) =
        true := by
  have hu := upper_r h r u w o hr
  have hd := update h r u b d q e hl hu (upper_unit f p y l ra h)
  simp only [Bool.and_eq_true,and_assoc]
  exact ⟨pass_seventh d q,strict hl h.rh,pass_scaled h r u w o,pass_lines h r u w o,
    strict hl hu,ih hd⟩


end SPR.N9.FreeEndgame
end
