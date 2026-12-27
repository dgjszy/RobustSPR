import SPR.General.Regular.Spectrum

/-!
# Quintic critical ordering with arbitrary leading intervals

The four later contacts use the two opposite even edges with the
same high odd edge. Their signs locate four further points.
-/

namespace SPR.N5.Raw

open Polynomial General General.Regular General.RadiusBound

noncomputable section

variable (D : Diagram 5)

/-- The phase word is forced, irrespective of which intervals collapse. -/
theorem word : D.cell 0 = 1 ∧ D.cell 1 = 1 ∧ D.cell 2 = 2 ∧ D.cell 3 = 2 ∧
    D.cell 4 = 3 ∧ D.cell 5 = 3 := by
  have ha := D.lower 0 (D.down 0 (by decide))
  have hb := D.upper 5 (D.up 5 (by decide))
  have hc := D.switch (by decide) (D.up 1 (by decide)) (D.down 2 (by decide))
  have hd := D.switch (by decide) (D.up 3 (by decide)) (D.down 4 (by decide))
  have he := D.mono (show (0 : Fin 6) ≤ 1 by decide)
  have hf := D.mono (show (2 : Fin 6) ≤ 3 by decide)
  have hg := D.mono (show (4 : Fin 6) ≤ 5 by decide)
  omega

/-- The projected even source has exactly the sign of the height
on the last four rows. -/
theorem row (i : Fin 6) {e : Bool} (hi : D.cell i = if e then 2 else 3) :
    D.rows.source i = vertex D.K e true ∧
    (if e then (evenAxis D.ref).eval (D.t i) < 0 else 0 < (evenAxis D.ref).eval (D.t i)) ∧
    (D.rows.height i < 0 → (edge D.K false e).eval (D.t i) < 0) ∧
    (0 < D.rows.height i → 0 < (edge D.K false e).eval (D.t i)) := by
  have hs := D.selected i
  have hsg := D.signs i
  have he : D.rows.source i = vertex D.K e true := by
    cases e <;> norm_num [hi, Loss.quadrantEvenNegative, Loss.quadrantOddNegative] at hs ⊢ <;>
      exact hs
  have hn : (oddAxis D.ref).eval (D.t i) < 0 := by
    have h := hsg.2
    cases e <;> norm_num [hi, Loss.quadrantOddNegative] at h <;> exact h
  have hv : (edge D.K false e).eval (D.t i) =
      -(D.t i) * (oddAxis D.ref).eval (D.t i) * D.rows.height i := by
    have h := (D.rows.contact i).even
    rw [he, vertex_even] at h
    exact h
  refine ⟨he, ?_, ?_⟩
  · have h := hsg.1
    cases e <;> norm_num [hi, Loss.quadrantEvenNegative] at h ⊢
    · exact lt_of_le_of_ne h (D.off i).1.symm
    · exact h
  · have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos (D.pos i)) hn
    rw [hv]
    exact ⟨mul_neg_of_pos_of_neg hp, mul_pos hp⟩

theorem root_up {p : ℝ[X]} {x y : ℝ} (h : x < y) (hx : p.eval x < 0) (hy : 0 < p.eval y) :
    ∃ z, x < z ∧ z < y ∧ p.eval z = 0 := by
  obtain ⟨z, ⟨ha, hb⟩, hz⟩ := intermediate_value_Ioo h.le p.continuous.continuousOn
    (show 0 ∈ Set.Ioo (p.eval x) (p.eval y) from ⟨hx, hy⟩)
  exact ⟨z, ha, hb, hz⟩

theorem root_down {p : ℝ[X]} {x y : ℝ} (h : x < y) (hx : 0 < p.eval x) (hy : p.eval y < 0) :
    ∃ z, x < z ∧ z < y ∧ p.eval z = 0 := by
  obtain ⟨z, ⟨ha, hb⟩, hz⟩ := intermediate_value_Ioo' h.le p.continuous.continuousOn
    (show 0 ∈ Set.Ioo (p.eval y) (p.eval x) from ⟨hy, hx⟩)
  exact ⟨z, ha, hb, hz⟩

end
end SPR.N5.Raw
