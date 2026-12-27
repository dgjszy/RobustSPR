import SPR.N8.Recovery.Weights

/-!
# Uniqueness from the recovered boundary rows

Any test of the original degree budgets which is weak on these
nine rows is a scalar multiple of the actual limiting reference.
The positivity of the seventh ordinary coefficient suffices here.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {u : Run K}

theorem Q_degree (u : Run K) : u.Q.natDegree = 3 := by
  refine le_antisymm (oddAxis_degree_le (natDegree_numeratorPoly_le _)) (le_natDegree_of_ne_zero ?_)
  rw [Q,coeff_oddAxis]
  exact mul_ne_zero (by norm_num) u.first_coeffs.2.2.ne'

theorem proportional {U V : ℝ[X]} (hV : V.natDegree ≤ 3)
    (hh : u.P * V = u.Q * U) : ∃ c : ℝ, U = u.P * C c ∧ V = u.Q * C c := by
  obtain ⟨e,d,he,hb,hd,_⟩ := u.weak_core
  have hcop : IsCoprime u.P u.Q := isCoprime_axes_of_hurwitz_factor he hb hd
  have hq : u.Q ≠ 0 := fun hz ↦ u.Q_zero.ne' (by simp [hz])
  obtain ⟨D,hD⟩ := hcop.symm.dvd_of_dvd_mul_left
    (show u.Q ∣ u.P * V by rw [hh]; exact dvd_mul_right _ _)
  have hdeg : D.natDegree = 0 := by
    by_cases hz : D = 0
    · simp [hz]
    rw [hD,natDegree_mul hq hz,u.Q_degree] at hV
    omega
  rw [eq_C_of_natDegree_eq_zero hdeg] at hD
  refine ⟨_,mul_left_cancel₀ hq ?_,hD⟩
  rw [← hh,hD]
  ring

namespace Grid

variable (g : u.Grid)

/-- Rigidity on just the nine selected boundary rows. -/
theorem unique_axes {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3)
    (h : ∀ j, 0 ≤ g.read U V j) :
    ∃ c : ℝ, U = u.P * C c ∧ V = u.Q * C c :=
  proportional hV (g.determinant hU hV h)

/-- In particular, both degree budgets can be used by a single real
polynomial with all nine independent coefficients. -/
theorem unique_polynomial {f : ℝ[X]} (hd : f.natDegree ≤ 8)
    (h : ∀ j, 0 ≤ g.read (evenAxis f) (oddAxis f) j) :
    ∃ c : ℝ, f = numeratorPoly u.b * C c := by
  obtain ⟨c,he,ho⟩ := g.unique_axes (evenAxis_degree_le hd) (oddAxis_degree_le hd) h
  refine ⟨c,?_⟩
  have h₁ := assemble_axes f
  have h₂ := assemble_axes (numeratorPoly u.b)
  rw [he,ho,P,Q] at h₁
  rw [← h₂,← h₁]
  simp only [assemble,mul_comp,C_comp,map_mul,expand_C]
  ring

end Grid
end
end SPR.N8.Shift.Run
