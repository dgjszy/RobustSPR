import SPR.N8.Cap445.Charts

/-!
# The complete finite list of coefficient comparisons
-/

namespace SPR.N8.Cap445

noncomputable section

namespace Chart

def shiftedRows := [near, long, middle, high]
def originalRows := [above, flat, small, low, below]

/-- A fixed list specifies the threshold, numerator and denominator. -/
def simple : List (ℕ × ℕ × ℕ) := [(3, 25, 24), (4, 11, 10), (10, 5, 4)]
def refined : List (ℕ × ℕ × ℕ) :=
  [(19, 90, 100), (18, 93, 100), (16, 97, 100), (14, 105, 100),
    (12, 116, 100), (10, 131, 100), (8, 160, 100), (6, 210, 100)]

def tests (ks : List Chart) (a c e : ℕ) : Bool := ks.all fun k => k.test a c e

set_option maxHeartbeats 5000000 in
-- Check the packed coefficients at all three thresholds.
/-- All four shifted rows with each of the three thresholds. -/
theorem shifted_pass :
    simple.all (fun h => tests shiftedRows h.1 h.2.1 h.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
-- Check the packed coefficients at all three thresholds.
/-- All five original rows with each of the eight thresholds. -/
theorem refined_pass :
    refined.all (fun h => tests originalRows h.1 h.2.1 h.2.2) = true := by
  decide +kernel

end Chart

end
end SPR.N8.Cap445
