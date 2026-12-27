import SPR.General.Regular.Roots
import SPR.N7.SepticAxisGeometry
import SPR.N7.BalancedRootCharts
import SPR.N7.ProjectiveCubicWidth

/-!
# Physical cubic charts for seventh-order boxes

All edge coefficients, including the coefficient of degree seven,
are the original endpoint values. Only the weak reference is monic.
-/

namespace SPR.N7.Raw

open Polynomial General General.Regular General.RadiusBound

noncomputable section

variable {a : ℝ[X]}

theorem even_triple (R : Reading 7 a) :
    evenAxis a = C (a.coeff 6) * sourceTriple (R.even 0) (R.even 1) (R.even 2) := by
  have hc : (evenAxis a).coeff 3 = -a.coeff 6 := by norm_num [coeff_evenAxis]
  have hd : (evenAxis a).natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero (evenAxis_degree_le R.degree.le)
      (hc.symm ▸ neg_ne_zero.mpr (R.positive (by decide : 6 ≤ 7)).ne')
  have he := R.even_factor
  rw [leadingCoeff, hd, hc] at he
  change evenAxis a = C (-a.coeff 6) * ∏ j : Fin 3, (X - C (R.even j)) at he
  rw [he, Fin.prod_univ_three, sourceTriple, map_neg]
  ring

theorem odd_triple (R : Reading 7 a) :
    oddAxis a = C (a.coeff 7) * sourceTriple (R.odd 0) (R.odd 1) (R.odd 2) := by
  have hc : (oddAxis a).coeff 3 = -a.coeff 7 := by norm_num [coeff_oddAxis]
  have hd : (oddAxis a).natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero (oddAxis_degree_le R.degree.le)
      (hc.symm ▸ neg_ne_zero.mpr (R.positive le_rfl).ne')
  have he := R.odd_factor
  rw [leadingCoeff, hd, hc] at he
  change oddAxis a = C (-a.coeff 7) * ∏ j : Fin 3, (X - C (R.odd j)) at he
  rw [he, Fin.prod_univ_three, sourceTriple, map_neg]
  ring

/-- Both kinds of phase crossings, before and after a sample. -/
structure Sides (R : Reading 7 a) (r : ℕ) (t : ℝ) : Prop where
  even : ∀ i : Fin 3, (2 * i.val + 1 ≤ r → R.even i < t) ∧ (r < 2 * i.val + 1 → t < R.even i)
  odd : ∀ i : Fin 3, (2 * i.val + 2 ≤ r → R.odd i < t) ∧ (r < 2 * i.val + 2 → t < R.odd i)

theorem sides (R : Reading 7 a) {w : ℝ} (hw : 0 < w) {r : ℕ}
    (hc : Loss.InPhaseCell r (rootPhase a w)) : Sides R r (w ^ 2) :=
  ⟨fun i ↦ phase_root_cell_order R.stable (by rw [R.degree]; decide) (R.even_pos i)
    hw (R.even_phase i) hc,
    fun i ↦ phase_root_cell_order R.stable (by rw [R.degree]; decide) (R.odd_pos i)
    hw (R.odd_phase i) hc⟩

variable (D : Diagram 7)

def refRoots : Reading 7 D.ref :=
  Reading.of_monic (by decide) D.monic D.data.exact_degree D.data.hurwitz

def roots (e o : Bool) : Reading 7 (vertex D.K e o) :=
  Classical.choice (Reading.exists_of_mem (by decide) D.data.stable (vertex_mem D.K e o))

theorem even_same (e o u : Bool) : (roots D e o).even = (roots D e u).even :=
  (roots D e o).same_even (roots D e u) (by rw [vertex_even, vertex_even])

theorem odd_same (o e u : Bool) : (roots D e o).odd = (roots D u o).odd :=
  (roots D e o).same_odd (roots D u o) (by rw [vertex_odd, vertex_odd])

theorem reference (i : Fin 8) {r : ℕ} (hi : D.cell i = r) :
    Sides (refRoots D) r (D.t i) :=
  sides _ (D.rows.contact i).pos (hi ▸ D.inside i)

theorem source (i : Fin 8) {e o : Bool} {r : ℕ} (he : D.rows.source i = vertex D.K e o)
    (hi : D.actual i = r) : Sides (roots D e o) r (D.t i) := by
  have h := D.source_inside i
  rw [he, hi] at h
  exact sides _ (D.rows.contact i).pos h

theorem middle (e o : Bool) : 0 < (edge D.K false e).eval ((roots D e o).odd 1) := by
  rw [← vertex_even D.K e o]
  exact middle_odd_eval_even_pos (roots D e o).toAxisRoots
    ((roots D e o).positive (by decide)) (even_triple (roots D e o))

end
end SPR.N7.Raw
