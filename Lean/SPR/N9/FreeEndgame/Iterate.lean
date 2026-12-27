import SPR.N9.FreeEndgame.Round
import SPR.N9.FreeCalc.Trace

/-!
# All iterations preserve the same physical chart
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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- The point need not be in the interior of a dyadic cell. Every
available restriction holds, and an unavailable test permits survival. -/
theorem survives (m : ℕ) (h : Fits v t) : FreeCalc.iterate m v = true := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    have r := FreeBounds.first h
    have u := FreeBounds.second h r
    have b := FreeCells.third h r u
    have d := FreeCells.fourth h r u b
    have g₁ := Bool.and_eq_true_iff.mpr ⟨FreeBounds.order h,pass_first h r⟩
    have g₂ := Bool.and_eq_true_iff.mpr ⟨g₁,pass_second h r u⟩
    have g₃ := Bool.and_eq_true_iff.mpr ⟨g₂,pass_third h r b⟩
    have g₄ := Bool.and_eq_true_iff.mpr ⟨g₃,pass_fourth h d⟩
    have w := FreeRates.fifth h r u b d
    have s := FreeGradient.sixth h r u b d w
    rw [FreeCalc.iterate]
    refine Bool.and_eq_true_iff.mpr ⟨g₄,Bool.or_eq_true_iff.mpr ?_⟩
    have test {f : FreeCalc.Range} {a : Axes} {z : Slope}
        (_ : First f t) (_ : Third a t) (_ : Sixth z t) :
        available v f a z = true ∨ available v f a z = false :=
      by cases available v f a z <;> simp
    rcases test r b s with ha|ha
    · right
      have ht := tilt_upper h r u b s ha
      have q := FreeFees.seventh h r u b d (height_upper r ht)
      have e := eighth h r u b d q
      have hl := retain_low h d q
      have o := ninth h r u w s ht hl.le
      exact finish_round h r u b d w q e o ht hl (fun {_} => ih)
    · exact Or.inl (by rw [ha]; rfl)

/-- If a real chart belongs to a blocked cell, follow a child containing
that same point until the leaf test contradicts survival. -/
theorem obstruct {cell : Tile} (hc : Blocked cell) (h : FreeBounds.Box cell t) : False := by
  induction hc with
  | leaf hp =>
    have hh := survives 5 (FreeBounds.begin_at h)
    exact Bool.noConfusion (hp.symm.trans hh)
  | branch i _ _ ih₁ ih₂ => exact (FreeBounds.branch h i).elim ih₁ ih₂


end SPR.N9.FreeEndgame
end
