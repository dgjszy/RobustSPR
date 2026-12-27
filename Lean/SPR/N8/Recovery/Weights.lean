import SPR.N8.Recovery.Grid

/-!
# Strictly positive quadrature after boundary recovery

The divided lower rows and the ordinary upper rows act on all five
even and four odd coefficients. Interpolation yields positive weights
for these same nine rows. Every weak test on them must be tight.
-/

namespace SPR.N8.Shift.Run.Grid

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {u : Run K} (g : u.Grid)

/-- Action of one limiting row on a pair of test axes. -/
def read (U V : ℝ[X]) (j : Fin 9) :=
  U.eval (g.x j) * g.even j + V.eval (g.x j) * g.odd j

/-- Reciprocal of the signed height times the physical node denominator. -/
def mass (j : Fin 9) := 1 / (g.height j * nodeDenominator g.x j)

theorem mass_pos (j : Fin 9) : 0 < g.mass j := by
  have h₁ := g.sign j
  have h₂ : 0 < (-1 : ℝ)^(8-j.val) * nodeDenominator g.x j :=
    signed_nodeDenominator_pos g.ordered j
  have h := mul_pos h₁ h₂
  rw [mul_mul_mul_comm] at h
  exact one_div_pos.mpr (pos_of_mul_pos_right h (mul_self_nonneg _))

theorem read_eq (U V : ℝ[X]) (j : Fin 9) :
    g.read U V j = g.height j * (u.P * V - u.Q * U).eval (g.x j) := by
  rw [read,(g.readings j).1,(g.readings j).2,eval_sub,eval_mul,eval_mul]
  ring

theorem budget {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3) :
    (u.P * V - u.Q * U).natDegree ≤ 7 := by
  have he : u.P.natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
  have ho : u.Q.natDegree ≤ 3 := oddAxis_degree_le (natDegree_numeratorPoly_le _)
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (add_le_add he hV))
    ((natDegree_mul_le ..).trans (add_le_add ho hU)))

/-- The moment is exact, with no constraint on the constant or leading
coefficients of the test. -/
theorem annihilates {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3) :
    ∑ j, g.mass j * g.read U V j = 0 := by
  rw [← sum_eval_div_nodeDenominator (k := 7) g.ordered.injective (budget (u := u) hU hV)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh := (mul_ne_zero_iff.mp (g.sign j).ne').2
  have hd := nodeDenominator_ne_zero g.ordered.injective j
  rw [mass,g.read_eq]
  field_simp

theorem tight {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3)
    (h : ∀ j, 0 ≤ g.read U V j) (j : Fin 9) : g.read U V j = 0 := by
  have hn (i : Fin 9) (_ : i ∈ Finset.univ) := mul_nonneg (g.mass_pos i).le (h i)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (g.annihilates hU hV)
  exact (mul_eq_zero.mp (hz j (Finset.mem_univ _))).resolve_left (g.mass_pos j).ne'

theorem determinant {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3)
    (h : ∀ j, 0 ≤ g.read U V j) : u.P * V = u.Q * U := by
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ g.ordered.injective ?_ ?_
  · intro j
    have hz := g.tight hU hV h j
    rw [g.read_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero_iff.mp (g.sign j).ne').2
  · rw [Fintype.card_fin]
    exact (budget (u := u) hU hV).trans_lt (by decide)

end
end SPR.N8.Shift.Run.Grid
