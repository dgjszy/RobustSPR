import SPR.N8.BandPaths

/-!
# Kernel evaluation of the five lists after the path tests

Each entry contains the full pair of cut positions. The empty double
endpoint list is used as an equality, without an assumption on the number
of unselected contacts.
-/

namespace SPR.N8.PhaseChart

/-- No pair of cuts passes the five tests in the double endpoint case. -/
theorem both_empty : both.survivors = [] := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Kernel reduction evaluates all five physical paths on 188 cut pairs.
/-- Sizes of the four remaining charts after the physical degree sieve. -/
theorem survivor_counts :
    [positive.survivors.length, negative.survivors.length,
      infinity.survivors.length, origin.survivors.length] = [37,37,6,6] := by
  decide +kernel

end SPR.N8.PhaseChart
