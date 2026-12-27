import SPR.N9.FifthSpan.Transfer
import SPR.N9.FifthSpan.Front

/-!
# A test on the early data of an actual single pair

All four one-ended orientations admit the lower bound on the fifth
position. For the single pair, the two outer poles give three further
tests with no late root on the right hand side.
-/
namespace SPR.N9
noncomputable section

open SPR.N8 FifthSpan

theorem FreePin.Layout.fifth_range (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) :
    (M.moved L).leastFifth < M.v - M.ω ∧ M.v - M.ω < (M.moved L).fifthMax := by
  obtain ⟨hu,he⟩ := M.early_rates hv
  exact ⟨(M.realFifth L).lower_location (M.free_matches L) he,hu⟩

namespace Pole44.Chart
variable (C : Chart)

theorem fifth_range (hs : C.row = 6) {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    (C.capture hs L).leastFifth < C.v ∧ C.v < (C.capture hs L).fifthMax := by
  obtain ⟨hu,he⟩ := C.early_rates hs hv
  exact ⟨(C.realFifth hs L).lower_location (C.single_matches hs L) he,hu⟩

/-- This test uses z computed from the early data only. The case z ≤ s is
left open. No regularity of either remaining spectral factor is assumed. -/
theorem early_three (hs : C.row = 6) {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    let D := C.capture hs L
    let z := D.leastFifth
    let K := D.earlyHead C.w z
    C.s < z → ∀ J, 0 < J → permits K (D.earlySide z) D.mass J → D.ThreeBounds K J := by
  intro D z K hz J hj ht
  obtain ⟨hl,hu⟩ := C.fifth_range hs hv
  let F := C.realFifth hs L
  obtain ⟨hk,ha⟩ := F.first_slide C.ws C.wξ hz hl hu
  obtain ⟨hq,hb⟩ := F.second_slide hz hl
  exact C.three_bounds hs hv hk hq ha.le hb.le hj ht

end Pole44.Chart
end
end SPR.N9
