import Mathlib.Tactic

/-!
# Final count contradiction in the proper-zero branch

The five consecutive reference-root cells have labels A, J, B, Q, A.
Six contacts with alternating signs cannot fit these cells once each
of the four parity-sign classes has capacity three.
-/

namespace SPR.N7

/-- The two outside cells have capacity one. A pair in an inside cell
starts at an odd zero-based index, since the global signs start positive
and a pair within one cell must have signs negative then positive. -/
theorem properZero_no_five_cell_counts {a₀ j b q a₄ : ℕ}
    (h₀ : a₀ ≤ 1) (h₄ : a₄ ≤ 1) (hj : j ≤ 2) (hq : q ≤ 2)
    (hsum : a₀ + j + b + q + a₄ = 6)
    (hDpos : b + q ≤ 3) (hDneg : a₀ + j + a₄ ≤ 3)
    (hCpos : a₀ + q + a₄ ≤ 3) (hCneg : j + b ≤ 3)
    (hpairJ : j = 2 → a₀ % 2 = 1)
    (hpairB : b = 2 → (a₀ + j) % 2 = 1)
    (hpairQ : q = 2 → (a₀ + j + b) % 2 = 1) : False := by
  have hJ : j = 3 - (a₀ + a₄) := by omega
  have hQ : q = 3 - (a₀ + a₄) := by omega
  have hB : b = a₀ + a₄ := by omega
  have hA : a₀ + a₄ = 1 ∨ a₀ + a₄ = 2 := by omega
  rcases hA with hA | hA
  · have hj₂ : j = 2 := by omega
    have hq₂ : q = 2 := by omega
    have hpj := hpairJ hj₂
    have hpq := hpairQ hq₂
    omega
  · have hb₂ : b = 2 := by omega
    have hp := hpairB hb₂
    omega

end SPR.N7
