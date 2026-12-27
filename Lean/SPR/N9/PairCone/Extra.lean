import SPR.N9.PairCone.Signs

/-!
# The exact numerator at arbitrary pole spacing
-/
namespace SPR.N9.PairCone
noncomputable section

namespace Arm
variable (P : Arm)

def K₂ (I : ℝ) := P.numerator I / ((P.v+I)*(P.Z+I))

theorem lane2 {I : ℝ} (hi : 0 ≤ I) :
    P.a*P.A*P.V*P.v*P.Z*
        (P.R+P.L*P.M*(P.Z+P.c+P.d*P.c/(P.Z+I))/(P.d+I)) ≤
      (P.M+I)*(P.H*P.K₂ I)/(P.V+I) := by
  have h₁ := add_pos_of_pos_of_nonneg P.vp hi
  have h₂ := add_pos_of_pos_of_nonneg P.Zp hi
  have h₃ := add_pos_of_pos_of_nonneg P.Vp hi
  have h₄ := add_pos_of_pos_of_nonneg P.dp hi
  unfold K₂
  field_simp
  have h := P.front hi
  unfold coefficient at h
  linarith only [h]

end Arm

end
end SPR.N9.PairCone
