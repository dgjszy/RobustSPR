import SPR.N8.Lower445.Anchor
import SPR.N8.Lower445.Read

/-!
# Select a strict translated witness with a nonnegative comparison at its first weak even zero
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


open Polynomial View

variable {K : Box 8}

/-- The displacement tolerance can be chosen after fixing the cut pair. -/
structure Selected (W : Witness K) (R : W.Regular) (c : ℝ) : Prop where
  small : c * W.atNode false (Early.position W.chart 0) < R.root false 0
  compare : 0 ≤ (evenEnd K true).eval (R.root false 0) + (evenEnd K false).eval (R.root false 0)

theorem select (u : Shift.Run K) (hc : u.cuts = (4, 8)) {c : ℝ} (hp : 0 < c) :
    ∃ (i : ℕ) (R : (u.s i).witness.Regular), Selected (u.s i).witness R c := by
  have tt (i : ℕ) : test (u.s i).witness.chart (u.s i).witness.cuts = true := by
    rw [u.chart i, u.repeated i, hc]
    exact selected
  have regs (i : ℕ) : (u.s i).witness.Regular := by
    have h := of_decide_eq_true (tt i)
    exact ⟨h.1.1, h.1.2.1⟩
  have ea (i : ℕ) : (u.s i).witness.atNode false
      (Early.position (u.s i).witness.chart 1) = u.point i 1 := by
    change (u.s i).witness.rows.node ((u.s i).witness.chart.rowIndex
      (Early.position (u.s i).witness.chart 1)) = _
    have he : (u.s i).witness.chart.rowIndex (Early.position (u.s i).witness.chart 1) = 1 := by
      rw [u.chart i]
      rfl
    rw [he]
    rfl
  let z (i : ℕ) := (regs i).root false 0
  have ha (i : ℕ) : z i < u.point i 1 := by
    rw [← ea i]
    exact (Chord44.placement (u.s i).witness (regs i) (of_decide_eq_true (tt i)).1).ra
  have he (i : ℕ) : (evenAxis (u.s i).weak).eval (z i) = 0 := (regs i).root_even false 0 rfl
  obtain ⟨i, hi, h⟩ := choose_root u hc z (fun i => (regs i).root_pos false 0) ha he c hp
  refine ⟨i, regs i, ?_, ?_⟩
  · have ht : (u.s i).witness.chart.rowIndex (Early.position (u.s i).witness.chart 0) = 0 := by
      rw [u.chart i]
      rfl
    change c * (u.s i).witness.rows.node ((u.s i).witness.chart.rowIndex
      (Early.position (u.s i).witness.chart 0)) < z i
    rw [ht]
    exact hi
  · have hr : 0 < z i := (regs i).root_pos _ _
    have hs := (reference_root_strict_pairing (u.s i).witness.stable
      (u.s i).witness.failed (u.s i).witness.cert hr).1 (he i) false
    simp only [Shift.Run.test, Test.poly, comparisonEven, comparisonOdd, if_neg (u.regular i),
      evenComparison, eval_add, eval_mul, eval_X, he i, zero_mul, zero_add] at h
    rw [mul_assoc (z i) _ ((oddEnd _ false).eval _)] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos hr hs)

end
end SPR.N8.Lower445
