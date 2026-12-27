import SPR.Common.Transport
import SPR.General.Lift.Even

/-!
# Exact numerators in both coefficient conventions

One frequency-zero argument gives both nonvanishing end coefficients.
It works even at order zero, independently of stability or the widths.
-/

namespace SPR.General

open Polynomial WideBoxes

/-- The same numerator works for all members and all real frequencies. -/
def ExactNumerator (n : ℕ) (mem : ℝ[X] → Prop) : Prop :=
  ∃ b : ℝ[X], b.natDegree = n ∧ b.coeff 0 * b.coeff n ≠ 0 ∧
    ∀ a, mem a → ∀ w : ℝ, 0 < ratioRe a b w

/-- Strict positivity at zero rules out a vanishing constant coefficient.
The actual degree then identifies the other endpoint with the leading coefficient. -/
theorem exactNumerator_iff (n : ℕ) {mem : ℝ[X] → Prop} (hne : ∃ a, mem a) :
    ExactNumerator n mem ↔
      ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, mem a → ∀ w : ℝ, 0 < ratioRe a b w := by
  constructor
  · rintro ⟨b, hd, _, hb⟩
    exact ⟨b, hd, hb⟩
  · rintro ⟨b, hd, hb⟩
    obtain ⟨a, ha⟩ := hne
    have hc : b.coeff 0 ≠ 0 := by
      intro h
      have hz := hb a ha 0
      simp [ratioRe, h] at hz
    have hne' : b ≠ 0 := by
      rintro rfl
      simp at hc
    have ht : b.coeff n ≠ 0 := by
      rw [← hd, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hne'
    exact ⟨b, hd, mul_ne_zero hc ht, hb⟩

/-- The monic formulation with explicit nonzero end coefficients. -/
theorem P.exact {n : ℕ} (h : P n) (K : Box n) (hs : K.Stable) :
    ExactNumerator n K.Contains :=
  (exactNumerator_iff n ⟨_, K.contains_monicPoly K.lower
    (fun i ↦ ⟨le_rfl, K.ordered i⟩)⟩).mpr (h K hs)

/-- The variable-leading formulation with explicit nonzero end coefficients. -/
theorem V.exact {n : ℕ} (h : V n) (K : RawBox n) (hs : K.Stable) :
    ExactNumerator n K.Contains :=
  (exactNumerator_iff n ⟨_, K.contains_polynomial K.lower
    (fun i ↦ ⟨le_rfl, K.ordered i⟩)⟩).mpr (h K hs)

end SPR.General
