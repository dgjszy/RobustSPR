import SPR.N8.Recovery.Endpoints
import SPR.N8.Recovery.Rigidity

/-!
# Positive weights with either endpoint present

A finite row is the divided lower or full upper physical functional.
The infinite row is the highest even coefficient. Both act on the
unrestricted five plus four test coefficients. The weights use the
compact node denominators, so they are defined even at infinity.
-/

namespace SPR.N8.Shift.Run.Track

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {u : Run K} (g : u.Track)

/-- Action of the actual limiting row, with the infinite endpoint retained. -/
def read (U V : ℝ[X]) (j : Fin 9) :=
  if g.z j = 1 then U.coeff 4
  else U.eval (g.x j) * g.rowEven j +
    V.eval (g.x j) * (g.factor j * (u.H (u.sideH j)).eval (g.x j))

/-- Height with respect to the compactified degree-seven determinant. -/
def height (j : Fin 9) :=
  if g.z j = 1 then 1 / (numeratorPoly u.b).coeff 7
  else (1 + g.x j)^7 * (g.factor j * u.slope j (g.x j))

theorem sign (j : Fin 9) : 0 < (-1 : ℝ)^(8-j.val) * g.height j := by
  rw [height]
  split
  · next he =>
    have hh := g.last_of_one he
    subst j
    simpa using one_div_pos.mpr u.first_coeffs.2.2
  · next he =>
    have hj := (g.mem j).2.lt_of_ne he
    have hx := g.nonneg hj
    rw [mul_left_comm,mul_left_comm ((-1 : ℝ)^(8-j.val))]
    exact mul_pos (by positivity) (mul_pos (g.factor_pos hj) (u.slope_sign (g.physical hj)))

/-- Compact masses in the recovered certificate. -/
def weight (j : Fin 9) := 1 / (g.height j * nodeDenominator g.z j)

theorem positive (j : Fin 9) : 0 < g.weight j := by
  have h₂ : 0 < (-1 : ℝ)^(8-j.val) * nodeDenominator g.z j :=
    signed_nodeDenominator_pos g.strict j
  have h := mul_pos (g.sign j) h₂
  rw [mul_mul_mul_comm] at h
  exact one_div_pos.mpr (pos_of_mul_pos_right h (mul_self_nonneg _))

variable {U V : ℝ[X]} (hU : U.natDegree ≤ 4) (hV : V.natDegree ≤ 3)

include hU hV

theorem read_eq (j : Fin 9) :
    g.read U V j = g.height j * compactScalarEval 7 (u.P * V - u.Q * U) (g.z j) := by
  unfold read height
  by_cases he : g.z j = 1
  · rw [if_pos he,if_pos he,he,compactScalarEval_one]
    have hp : u.P.coeff 4 = 0 := by
      rw [P,coeff_evenAxis]
      exact mul_eq_zero_of_right _ (g.tail he).1
    have hq : u.Q.coeff 3 = -(numeratorPoly u.b).coeff 7 := by
      norm_num [Q,coeff_oddAxis]
    have hd : u.P.natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
    have ho := u.Q_degree
    rw [coeff_sub,show 7 = 4+3 by rfl,coeff_mul_add_eq_of_natDegree_le hd hV,
      show 4+3 = 3+4 by rfl,coeff_mul_add_eq_of_natDegree_le ho.le hU,hp,hq]
    have hn := u.first_coeffs.2.2
    field_simp
    ring
  · have hj := (g.mem j).2.lt_of_ne he
    have hx := g.nonneg hj
    obtain ⟨ha,hb⟩ := g.finite_readings hj
    rw [if_neg he,if_neg he,← g.inverse hj,
      compactScalarEval_at_physical (Grid.budget hU hV) hx,eval_sub,eval_mul,eval_mul,ha,hb]
    field_simp
    ring

/-- All nine row masses are strictly positive and kill the complete test space. -/
theorem annihilates : ∑ j, g.weight j * g.read U V j = 0 := by
  have hs := sum_eval_div_nodeDenominator (k := 7) g.strict.injective
    (compactScalarPolynomial_degree_le 7 (u.P * V - u.Q * U))
  rw [← hs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh := (mul_ne_zero_iff.mp (g.sign j).ne').2
  have hd := nodeDenominator_ne_zero g.strict.injective j
  rw [weight,g.read_eq hU hV,eval_compactScalarPolynomial]
  field_simp

theorem tight (h : ∀ j, 0 ≤ g.read U V j) (j : Fin 9) : g.read U V j = 0 := by
  have hn (i : Fin 9) (_ : i ∈ Finset.univ) := mul_nonneg (g.positive i).le (h i)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (g.annihilates hU hV)
  exact (mul_eq_zero.mp (hz j (Finset.mem_univ _))).resolve_left (g.positive j).ne'

end
end SPR.N8.Shift.Run.Track
