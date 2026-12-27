import SPR.N8.Obstruction.Factors

/-!
# A missing corner forces four contacts at a specified upper even corner

This check runs on the full direct lists, before imposing any condition on
a repeated sequence. Hence it concerns the original box itself. In the
infinity chart all four corners must occur at positive finite frequencies.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

namespace PhaseChart

/-- A missing corner determines the saturated one. The odd selector at
that corner is the exclusive disjunction of the two omitted selectors. -/
def omission (k : PhaseChart) (c : ℕ × ℕ) : Prop :=
  ∀ e o : Bool, (k.hits c.1 c.2 e o).card = 0 →
    k.dropTop = 0 ∧ (k.hits c.1 c.2 true (e != o)).card = 4 ∧
    ∀ i j : Bool, (i,j) = (e,o) ∨ 0 < (k.hits c.1 c.2 i j).card

instance (k : PhaseChart) (c : ℕ × ℕ) : Decidable (omission k c) := by
  unfold omission
  infer_instance

set_option maxHeartbeats 8000000 in
-- Evaluate the direct charts with their full lists of actual cuts.
theorem omissions (k : PhaseChart) : (Origin.finite k).all (fun c ↦ decide (k.omission c)) := by
  cases k <;> decide +kernel

end PhaseChart

variable {K : Box 8} (W : Witness K)

namespace Witness

/-- An index set empty at a prescribed corner forces the specified four hits
and nonempty index sets at both of the other corners. -/
theorem omitted (e o : Bool) (he : (W.chart.hits W.left W.right e o).card = 0) :
    W.chart.dropTop = 0 ∧ (W.chart.hits W.left W.right true (e != o)).card = 4 ∧
    ∀ i j : Bool, (i,j) = (e,o) ∨ 0 < (W.chart.hits W.left W.right i j).card :=
  of_decide_eq_true (List.all_eq_true.mp W.chart.omissions W.cuts W.mem_origin) e o he

/-- The selected corners are evaluated at the actual physical positions. -/
theorem hit_zero (e o : Bool) {i : Fin W.chart.rows}
    (hi : i ∈ W.chart.hits W.left W.right e o) :
    (View.spectrum K W.poly false e o).eval (W.alternating.x i) = 0 := by
  obtain ⟨he,ho⟩ := (Finset.mem_filter.mp hi).2
  have h (a c : Bool) : View.spectrum K W.poly false a c =
      evenAxis W.poly * evenEnd K a + X * oddAxis W.poly * oddEnd K c := by cases c <;> rfl
  rw [h,← he,← ho,eval_add,eval_mul,eval_mul,eval_mul,eval_X,
    W.alternating.even,W.alternating.odd]
  ring

theorem has_no_hit (e o : Bool)
    (h : ∀ t : ℝ, 0 < t → 0 < (View.spectrum K W.poly false e o).eval t) :
    (W.chart.hits W.left W.right e o).card = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  exact (h _ (W.alternating.pos i)).ne' (W.hit_zero e o hi)

/-- Four selected positions saturate the spectrum exactly. -/
theorem four_square (e o : Bool)
    (hc : (W.chart.hits W.left W.right e o).card = 4) :
    ∃ a : ℝ, 0 < a ∧ View.spectrum K W.poly false e o =
      C a * contactSquares W.alternating.x (W.chart.hits W.left W.right e o) := by
  have hg := W.spectrum_zero false e o W.offset_zero
  have hn : View.spectrum K W.poly false e o ≠ 0 := by intro he; simp [he] at hg
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (View.spectrum K W.poly false e o).eval t := by
    rcases ht.eq_or_lt with h | h
    · exact h ▸ hg.le
    · exact W.spectrum_nonneg false e o t h
  obtain ⟨q,hq,hd,hv⟩ := deflate_contacts W.alternating.ordered.injective
    (W.chart.hits W.left W.right e o) hp hn
    (fun i hi ↦ ⟨W.alternating.pos i,W.hit_zero e o hi⟩)
  have hb := W.spectrum_degree false e o
  have hz : q.natDegree = 0 := by omega
  rw [hz] at hv
  obtain ⟨a,ha,rfl⟩ := hv
  refine ⟨a,ha.lt_of_ne ?_,hq.trans (mul_comm _ _)⟩
  intro he
  apply hn
  rw [hq,← he,map_zero,mul_zero]

end Witness
end
end SPR.N8
