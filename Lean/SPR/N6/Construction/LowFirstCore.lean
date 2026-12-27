import SPR.N6.Algebra.Tail.LowFirstCentroid
import SPR.N6.Construction.CoreConcavity

/-!
# The low first-ratio core on the entire closed frequency interval

The four-point centroid estimate discharges the low first endpoint.
The two upper-ratio core signs are the remaining tail hypotheses.
-/
namespace SPR.N6
noncomputable section
open Polynomial

namespace EvenGeometry
variable {B : Box6}

/-- The first low ratio endpoint is nonnegative at every required finite frequency. -/
theorem low_core_first_nonnegative (q : EvenGeometry B) (t : ℝ)
    (ht0 : 0 ≤ t) (htB : t ≤ q.B) :
    0 ≤ Tail.RootSource.core true q.a q.A q.B q.b q.c q.C 1 t := by
  obtain ⟨hw₂, hw₁, _⟩ := q.widths
  exact Tail.LowFirstCentroid.nonnegative q.a_pos q.a_lt_A q.A_lt_B q.B_lt_b
    q.b_lt_c q.c_lt_C hw₂ hw₁ ht0 htB

/-- Only the two upper-ratio quadratic cores remain as universal tail obligations. -/
theorem synthesis_of_upper_ratio_cores (q : EvenGeometry B) (hB : B.RobustlyHurwitz)
    (hhigh : ∀ t : ℝ, q.b ≤ t → 0 ≤
      Tail.RootSource.core false q.a q.A q.B q.b q.c q.C ((q.c-q.A)/(q.b-q.B)) t)
    (hlow : ∀ t : ℝ, 0 ≤ t → t ≤ q.B → 0 ≤
      Tail.RootSource.core true q.a q.A q.B q.b q.c q.C ((q.c-q.A)/(q.b-q.B)) t) :
    ∃ b : ℝ[X], b.natDegree = 6 ∧
      ∀ a : Poly6, B.Contains a → FrequencySPR a.toPoly b :=
  q.synthesis_of_core_ratio_endpoints hB hhigh q.low_core_first_nonnegative hlow

end EvenGeometry
end
end SPR.N6
