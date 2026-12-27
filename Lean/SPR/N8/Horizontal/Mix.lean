import SPR.N8.Horizontal.Points

/-!
# Identities for tight interval bounds at the interior point
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem pzero : F.P₀ = 1 - 1 / (1 + F.k / F.w) := by
  have := F.kp
  have := F.wp
  unfold P₀
  field_simp
  ring

theorem pone : F.P₁ = 1 - 1 / (1 + (F.k / F.w + F.z)) := by
  have := F.kp
  have := F.wp
  have := F.zp
  rw [P₁,F.sw]
  field_simp
  ring

theorem ptwo : F.P₂ = 1 / (2 + F.k / F.s) := by
  have := F.kp
  have := F.sp
  unfold P₂
  field_simp
  ring

theorem vzero : F.v₀ = 1 / (1 + F.k / F.s) := by
  have := F.kp
  have := F.sp
  unfold v₀
  field_simp
  ring

theorem pthree : F.P₃ = 1 - F.v₀ := by
  have := F.kp
  have := F.sp
  unfold P₃ v₀
  field_simp
  ring

theorem pone_le : F.P₁ ≤ 1 := (div_le_one
  (add_pos (add_pos F.kp F.sp) F.wp)).mpr (le_add_of_nonneg_right F.wp.le)

theorem ptwo_le : F.P₂ ≤ 1 := (div_le_one
  (add_pos (add_pos F.kp F.sp) F.sp)).mpr (le_add_of_nonneg_left (add_pos F.kp F.sp).le)

theorem pthree_le : F.P₃ ≤ 1 := (div_le_one (add_pos F.kp F.sp)).mpr
  (le_add_of_nonneg_right F.sp.le)

theorem v_le : F.v₀ ≤ 1 := (div_le_one (add_pos F.kp F.sp)).mpr
  (le_add_of_nonneg_left F.kp.le)

end Scale

end
end SPR.N8.Horizontal
