import SPR.General.Lift.Reversal

/-!
# Repairing both end frequencies of one common polynomial

A direction strict at every nonzero frequency and nonnegative at
both compact endpoints suffices. No uniform lower bound on the
open frequency axis is required.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

theorem solved_of_open_axis {n : ℕ} {K : RawBox n} (hs : K.Stable)
    {b : ℝ[X]} (hd : b.natDegree ≤ n) (h₀ : 0 ≤ b.coeff 0) (h₁ : 0 ≤ b.coeff n)
    (hb : ∀ a, K.Contains a → ∀ w : ℝ, 0 < w^2 → 0 < Segment.pairing a b w) : K.Solved := by
  let v : RowSpace n := fun j ↦ b.coeff j
  let d : RowSpace n := fun _ ↦ 1
  have hv : numeratorPoly v = b := numeratorPoly_eq_of_degree hd
  have hh (r : RowSpace n) (hr : r ∈ K.rows) :
      0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d) := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩ := hr
    change x ∈ Icc (0 : ℝ) 1 at hx
    let a := numeratorPoly q
    have ha : K.Contains a := K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    change 0 ≤ rowDot (compactRow a x) v ∧
      (rowDot (compactRow a x) v = 0 → 0 < rowDot (compactRow a x) d)
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, rowDot_compactRow_zero, rowDot_compactRow_zero]
      exact ⟨mul_nonneg h₀ (K.coeff_pos ha 0).le,
        fun _ ↦ mul_pos zero_lt_one (K.coeff_pos ha 0)⟩
    rcases lt_or_eq_of_le hx.2 with h' | h'
    · obtain ⟨w, hw, rfl⟩ := Loss.physical_point ⟨h, h'⟩
      rw [rowDot_at_frequency ha.1.le, hv]
      have ht := div_pos (hb a ha w hw) (show 0 < (1+w^2)^n by positivity)
      exact ⟨ht.le, fun he ↦ (ht.ne' he).elim⟩
    · rw [h', rowDot_compactRow_one ha.1.le, rowDot_compactRow_one ha.1.le]
      exact ⟨mul_nonneg h₁ (K.coeff_pos ha (Fin.last n)).le,
        fun _ ↦ mul_pos zero_lt_one (K.coeff_pos ha (Fin.last n))⟩
  obtain ⟨_, _, hstrict⟩ := K.correction v d hh
  exact ⟨_, K.solution_of_rows hs _ hstrict⟩

end SPR.General.WideBoxes.RawBox
