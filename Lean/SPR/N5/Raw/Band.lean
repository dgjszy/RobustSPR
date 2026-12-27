import SPR.N5.Raw.Order
import SPR.General.Regular.Alternation

/-!
# A degree-seven obstruction for the quintic word

Join the two even edges along the high odd edge. At a contact the
resulting polynomial equals minus the reference even component times
a nonzero square. At an even-edge root only the other edge remains.
-/

namespace SPR.N5.Raw

open Polynomial General General.Regular General.RadiusBound

noncomputable section

variable (D : Diagram 5)

/-- The single polynomial used for all eight sign tests. -/
def band : ℝ[X] :=
  evenAxis D.ref * (edge D.K false false * edge D.K false true) +
    X * oddAxis D.ref * edge D.K true true * (edge D.K false false + edge D.K false true)

theorem band_top : Top 7 (band D) := by
  have he (e : Bool) : Top 2 (edge D.K false e) := by
    refine ⟨edge_even_degree _ _, ?_⟩
    rw [← vertex_even D.K e e, coeff_evenAxis]
    norm_num
    exact D.K.coeff_pos (vertex_mem D.K e e) 4
  have ho : Top 2 (edge D.K true true) := by
    refine ⟨edge_odd_degree _ _, ?_⟩
    rw [← vertex_odd D.K true true, coeff_oddAxis]
    norm_num
    exact D.K.coeff_pos (vertex_mem D.K true true) 5
  have hb : Top 2 (oddAxis D.ref) := by
    refine ⟨oddAxis_degree_le D.data.degree, ?_⟩
    norm_num [coeff_oddAxis]
    exact D.data.positive le_rfl
  have hx : Top 1 (X : ℝ[X]) := ⟨natDegree_X.le, by simp⟩
  have hl := (natDegree_mul_le ..).trans
    (add_le_add (evenAxis_degree_le D.data.degree) ((he false).mul (he true)).degree)
  exact (((hx.mul hb).mul ho).mul ((he false).add (he true))).lower
    (hl.trans_lt (by decide))

theorem band_low {t : ℝ} (ht : 0 < t) (hz : (edge D.K false false).eval t = 0) :
    0 < (band D).eval t := by
  have hh := D.data.toWeak.edge_lt false ht
  rw [hz] at hh
  simp only [band, eval_add, eval_mul, eval_X, hz, zero_mul, mul_zero, zero_add]
  exact mul_pos (D.spec_at_even_zero true ht hz) hh

theorem band_high {t : ℝ} (ht : 0 < t) (hz : (edge D.K false true).eval t = 0) :
    (band D).eval t < 0 := by
  have hh := D.data.toWeak.edge_lt false ht
  rw [hz] at hh
  simp only [band, eval_add, eval_mul, eval_X, hz, mul_zero, zero_add, add_zero]
  exact mul_neg_of_pos_of_neg (D.spec_at_even_zero true ht hz) hh

theorem band_row (i : Fin 6) {e : Bool} (hi : D.rows.source i = vertex D.K e true) :
    (band D).eval (D.t i) =
      -((evenAxis D.ref).eval (D.t i)) * ((edge D.K false e).eval (D.t i))^2 := by
  have hz := D.spec_hit i hi
  rw [D.spec_eval _ _ _ (D.pos i).le] at hz
  simp only [band, eval_add, eval_mul, eval_X]
  cases e <;> linear_combination
    ((edge D.K false false).eval (D.t i) + (edge D.K false true).eval (D.t i)) * hz

theorem band_pos (i : Fin 6) (hi : D.cell i = 2) : 0 < (band D).eval (D.t i) := by
  obtain ⟨hs, he, _⟩ := row D i (e := true) hi
  rw [band_row D i hs]
  exact mul_pos (neg_pos.mpr he)
    (sq_pos_of_ne_zero (D.spec_off (D.pos i) (D.spec_hit i hs)).2.2.1)

theorem band_neg (i : Fin 6) (hi : D.cell i = 3) : (band D).eval (D.t i) < 0 := by
  obtain ⟨hs, he, _⟩ := row D i (e := false) hi
  rw [band_row D i hs]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos he)
    (sq_pos_of_ne_zero (D.spec_off (D.pos i) (D.spec_hit i hs)).2.2.1)

end
end SPR.N5.Raw
