import SPR.N9.RiseCover.Ban
import SPR.N9.RiseData.Charged

/-!
# The high quotient must fall strictly between the first and fifth free rows

This is a necessary condition on a realization of the regular last word.
No extra conditions are imposed on the first row, on the location of the
peak among the four fixed-side rows, or on the ordering of the two prices.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

/-- A physical peak realizes all four parts of the quantitative bill. -/
def charge (ht : lifted M) (q : Secant.Peak M) : RiseCover.Charge (actual M ht) where
  u := q.x
  A := highL q
  B := highR q
  m := joint q
  up := q.xp
  ux := ux q
  ap := hlp q
  bp := hrp q
  al := left_bound q ht
  bl := right_bound q
  joint := joint_bound q ht
  mu := joint_small q
  bill := bill q ht

/-- The entire rising range, including equality, is impossible. -/
theorem no_lift : ¬ lifted M := by
  intro ht
  obtain ⟨q⟩ := Secant.exists_peak M
  exact RiseCover.impossible (actual M ht) (charge M ht q)

/-- The signed strict inequality at the same first and fifth positions. -/
theorem fall : ψ M (f M) < ψ M (a M) :=
  lt_of_not_ge (fun h => no_lift M ((lifted_iff M).mpr h))

end SPR.N9.RiseData
end
