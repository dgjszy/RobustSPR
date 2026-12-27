import SPR.N9.PairCone.Witness

/-!
# The correction term for two distinct inverse factors
-/
namespace SPR.N9.PairCone
noncomputable section

/-- The last summand is multiplied by Z/(Z+I) relative to the estimate
obtained by treating the second pole as if it had the first spacing. -/
theorem collect_two {v V Z I : ℝ} (hv : 0 < v) (hV : 0 < V) (hz : 0 < Z)
    (hi : 0 ≤ I) (K U C n y : ℝ) :
    v*Z*V*(K/(v*Z*V) + U*V*((C/Z + n*y/v + n*y*Z/(v*(v+I)))/(Z+I))) =
      ((v+I)*(Z+I)*K + V*(v+I)*(v*(U*V*C) + Z*(n*U*y*V)) +
        V*Z^2*(n*U*y*V))/((v+I)*(Z+I)) := by
  have := add_pos_of_pos_of_nonneg hv hi
  have := add_pos_of_pos_of_nonneg hz hi
  field_simp
  ring

end
end SPR.N9.PairCone
