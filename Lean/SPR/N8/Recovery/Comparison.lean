import SPR.N8.Recovery.Uniqueness

/-!
# Comparing different runs over the same original box

An increase in the retained even width can only decrease the
worst pairing at each test node. On a selected finite upper row
the even value is strictly negative. The recovered weights therefore
rule out an increase once the two weak references are proportional.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {u v : Run K}

theorem upper_used (u : Run K) : ∃ j : Fin 9, j ≠ 8 ∧ u.sideE j = true := by
  have hh : u.sideE 0 = true ∨ u.sideE 1 = true ∨ u.sideE 5 = true := by
    simp [sideE,digit,PhaseChart.cell,PhaseChart.base,PhaseChart.offset,quadrantEvenNegative]
    split_ifs <;> omega
  rcases hh with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨5,by decide,h⟩

theorem upper_lt (h : u.θ < v.θ) {x : ℝ} (hx : 0 ≤ x) : u.F.eval x < v.F.eval x := by
  rw [u.upper_eval,v.upper_eval]
  have hp := (parity_widths_pos u.base.stable u.base.failed
    (add_pos_of_nonneg_of_pos hx (firstEven_pos u.base.stable))).1
  exact add_lt_add_right (mul_lt_mul_of_pos_right h hp) _

theorem competitor (h : u.θ ≤ v.θ) (o : Bool) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ v.P.eval x * u.F.eval x + x * v.Q.eval x * (u.H o).eval x := by
  rcases le_total 0 (v.P.eval x) with hp | hp
  · have h₁ : v.A.eval x ≤ u.F.eval x := (u.even_gap_pos hx).le
    exact (v.corner_nonneg o hx).1.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left h₁ hp) _)
  · have h₁ : u.F.eval x ≤ v.F.eval x := by
      rcases h.eq_or_lt with he | hl
      · rw [F,F,he]
      · exact (upper_lt hl hx).le
    have h₂ := (v.corner_nonneg o hx).2
    rw [upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at h₂
    exact h₂.trans (add_le_add_left (mul_le_mul_of_nonpos_left h₁ hp) _)

namespace Track

variable (g : u.Track)

theorem weak_rows (h : u.θ ≤ v.θ) (j : Fin 9) : 0 ≤ g.read v.P v.Q j := by
  rw [read]
  split
  · rw [P,coeff_evenAxis]
    norm_num
    exact v.top_nonneg
  · next he =>
    have hx := g.nonneg ((g.mem j).2.lt_of_ne he)
    unfold rowEven factor
    split
    · rw [← mul_assoc, mul_comm (v.Q.eval _)]
      exact competitor h _ hx
    · rw [one_mul]
      have hh := v.lower_nonneg (u.sideH j) hx
      rw [lowerSpectrum,eval_add,eval_mul,eval_mul] at hh
      exact hh

theorem strict_upper {j : Fin 9} (hj : g.z j < 1) (he : u.sideE j = true) :
    u.P.eval (g.x j) < 0 := by
  have hx := g.physical hj
  exact lt_of_le_of_ne (le_of_tendsto (u.tend_even hx)
    (Eventually.of_forall fun n ↦ ((u.sides n j).1.mp he).le)) (u.limit_axes hx).1

include g in
theorem fraction_eq (h : u.θ ≤ v.θ) : u.θ = v.θ := by
  have hd : v.P.natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
  have ho := v.Q_degree.le
  have hpoly := g.unique_axes hd ho (g.weak_rows h)
  obtain ⟨d,hpd,hqd⟩ := hpoly
  have hδ : 0 < d := by
    have hh := v.Q_zero
    rw [hqd,eval_mul,eval_C] at hh
    exact pos_of_mul_pos_right hh u.Q_zero.le
  obtain ⟨j,hj,he⟩ := u.upper_used
  have hj' := g.finite hj
  have ht := g.tight hd ho (g.weak_rows h) j
  rw [read,if_neg hj'.ne,rowEven,factor,if_pos he,if_pos he] at ht
  have hn : v.P.eval (g.x j) < 0 := by
    rw [hpd,eval_mul,eval_C]
    exact mul_neg_of_neg_of_pos (g.strict_upper hj' he) hδ
  refine h.eq_or_lt.resolve_right fun hh ↦ ?_
  have hx := g.nonneg hj'
  have h₁ := mul_lt_mul_of_neg_left (upper_lt hh hx) hn
  have h₂ := (v.corner_nonneg (u.sideH j) hx).2
  rw [upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at h₂
  change 0 ≤ _ + _ * (u.H (u.sideH j)).eval _ at h₂
  linarith only [h₁,h₂,ht]

end Track
end
end SPR.N8.Shift.Run
