import SPR.N9.Middle.Pair
import SPR.N9.Plane.Reduce
import SPR.N9.Bend.Final

/-!
# The strict prefix comparison and the four non-palindromic negative patterns
-/
namespace SPR.N9.Middle
noncomputable section

open Normal Polynomial

/-- Equation (1689) for every permitted peel. No later contact is required here. -/
theorem exceeds (L : Bend.Fan) {q : ℝ[X]} (hq : Ratio.Peel L.P q L.a L.b L.w) :
    L.exceeds q :=
  Plane.prefix_bound (fun _ g => g.impossible) L hq

/-- The actual fourth contact contradicts the prefix comparison, in either orientation. -/
def sector : Exclusion where
  test d := (d.chart == .negative) && Bend.four d
  reject := by
    intro K b d R h
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨L,q,_,hq⟩ := Bend.extract R (eq_of_beq hc)
    exact (hq.fourth hd).2.2 (exceeds L hq.peel)

def exclusion : Exclusion := Beam.exclusion.merge sector

set_option maxHeartbeats 24000000 in
-- The count is reduced over the original list and all prior exclusions.
/-- Twenty-six patterns remain, including one regular negative pattern. -/
theorem count : exclusion.remaining.length = 26 ∧
    (exclusion.remaining.filter (fun d => d.chart == .negative)).length = 1 := by
  decide +kernel

end
end SPR.N9.Middle
