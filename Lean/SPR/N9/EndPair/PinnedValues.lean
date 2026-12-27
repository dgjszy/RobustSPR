import SPR.N9.EndPair.Changed

/-!
# Endpoint readings before the choice of first windows
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

theorem nonneg (u v : Bool) {t : ℝ} (ht : 0 < t) : 0 ≤ (C.sheet u v).eval t := by
  have h := C.reverse u v (inv_pos.mpr ht)
  rw [inv_inv] at h
  rw [h]
  exact mul_nonneg (pow_pos ht _).le (C.M.nonneg _ _ _ (inv_pos.mpr ht).le)

theorem atPin (k : Fin 10) (hk : 0 < C.M.t k) (b : Bool)
    (h₀ : choice false ((route C.late).cell k) = b) (h₁ : choice true ((route C.late).cell k) = b) :
    (C.sheet b b).eval (C.x k) = 0 := by
  have hz := C.M.contact k
  rw [h₀,h₁] at hz
  rw [x,C.reverse b b hk,hz,mul_zero]

theorem pinned (k : Fin 10) (hk : 0 < k)
    (h₀ : choice false ((route C.late).cell k) = true)
    (h₁ : choice true ((route C.late).cell k) = true) :
    (C.sheet true true).eval (C.x k) = 0 := C.atPin k (C.tp k hk) true h₀ h₁

theorem upper_zero (k : Fin 10) (hk : 0 < k)
    (h₀ : choice false ((route C.late).cell k) = true)
    (h₁ : choice true ((route C.late).cell k) = true) :
    (C.F false*C.H false*C.sheet true true).eval (C.x k) = 0 := by
  rw [eval_mul,C.pinned k hk h₀ h₁,mul_zero]

end
end SPR.N9.EndPair.Chart
