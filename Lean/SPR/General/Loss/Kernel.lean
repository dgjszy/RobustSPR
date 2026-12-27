import SPR.General.Loss.Reference
import SPR.General.Loss.Determinant

/-!
# The one-dimensional kernel of the contact determinant

One of the two parity blocks is known to attain its allowed degree,
irrespective of the endpoint behavior of the reference.
-/

namespace SPR.General.Loss

open Polynomial RadiusBound

variable {n : ℕ} {K : Box n} {b f : ℝ[X]}

private theorem constant_factor {P Q U V : ℝ[X]} (hc : IsCoprime P Q)
    (hp : P ≠ 0) (hd : U.natDegree ≤ P.natDegree) (he : Q * U = P * V) :
    ∃ c : ℝ, U = P * C c ∧ V = Q * C c := by
  obtain ⟨p,hp'⟩ := hc.dvd_of_dvd_mul_left
    (show P ∣ Q * U by rw [he]; exact dvd_mul_right _ _)
  have hz : p.natDegree = 0 := by
    by_cases h : p = 0
    · simp [h]
    rw [hp',natDegree_mul hp h] at hd
    omega
  rw [eq_C_of_natDegree_eq_zero hz] at hp'
  refine ⟨p.coeff 0,hp',?_⟩
  apply mul_left_cancel₀ hp
  rw [← he,hp']
  ring

/-- No nonconstant common multiplier survives the physical degree bound. -/
theorem Reference.kernel (h : Reference K b) (hd : f.natDegree ≤ n) (he : det b f = 0) :
    ∃ c : ℝ, f = b * C c := by
  have hh : evenAxis b * oddAxis f = oddAxis b * evenAxis f := sub_eq_zero.mp he
  have hn := h.order
  have ht := h.inner_pos.2.ne'
  have hboth : ∃ c : ℝ, evenAxis f = evenAxis b * C c ∧ oddAxis f = oddAxis b * C c := by
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have ho : (oddAxis b).coeff ((n - 1)/2) ≠ 0 := by
        rw [coeff_oddAxis,show 2 * ((n - 1)/2) + 1 = n - 1 by omega]
        exact mul_ne_zero (by positivity) ht
      have hnz : oddAxis b ≠ 0 := fun h ↦ ho (by simp [h])
      obtain ⟨c,h₁,h₂⟩ := constant_factor h.coprime.symm hnz
        ((oddAxis_degree_le hd).trans (le_natDegree_of_ne_zero ho)) hh
      exact ⟨c,h₂,h₁⟩
    · have hv : (evenAxis b).coeff (n/2) ≠ 0 := by
        rw [coeff_evenAxis,show 2 * (n/2) = n - 1 by omega]
        exact mul_ne_zero (by positivity) ht
      have hnz : evenAxis b ≠ 0 := fun h ↦ hv (by simp [h])
      exact constant_factor h.coprime hnz
        ((evenAxis_degree_le hd).trans (le_natDegree_of_ne_zero hv)) hh.symm
  obtain ⟨c,hE,hO⟩ := hboth
  refine ⟨c,?_⟩
  have ha := assemble_axes f
  rw [hE,hO] at ha
  rw [← assemble_axes b,← ha]
  simp only [assemble,mul_comp,C_comp,map_mul,expand_C]
  ring

end SPR.General.Loss

