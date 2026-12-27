import SPR.General.Split.Stability
import SPR.General.Witness.Frontier
import SPR.General.Leading

/-!
# Exact elimination of the endpoints for prescribed-position failure

A fixed box has a strict certificate precisely when it is stable and
has no weak direction. For failure somewhere on a support one may open
only the already moving intervals before extracting a strict certificate.
Both problems admit rational cuts, nodes and weights.
-/

namespace SPR.General.Split

open WideBoxes

variable {n r : ℕ} {K : RawBox n} {S : Finset (Fin (n + 1))}

/-- At a fixed box the strict design systems detect strict obstruction. -/
theorem fixed_iff (hn : 2 ≤ n) :
    K.Stable ∧ K.NegativeTests ↔ ∃ r : ℕ, r ≤ n + 1 ∧
      ∃ G : Grid ℚ (n - 2) r, G.Regular ∧ StrictBoth G.real K := by
  constructor
  · rintro ⟨hs, hf⟩
    obtain ⟨r, hr, v, q, w, hq, hw, hc⟩ := Witness.strict_of_tests hf
    obtain ⟨d, hd, hm, hx⟩ := rational_cuts (by omega) hs
    let G : Grid ℚ (n - 2) r := ⟨d, fun i ↦ q i ^ 2, w⟩
    have hg : G.Regular := ⟨hd, hm, fun i ↦ pow_pos (hq i) _, hw⟩
    refine ⟨r, hr, G, hg, ?_⟩
    have hy (p) (hp : p ≤ 1) : Separated G.real K p := hx r _ _ p hp
    exact of_rows (by omega) ⟨hy 0 zero_le_one, hy 1 le_rfl⟩ (fun i ↦ K.corner (v i))
      (fun i ↦ K.corner_contains _) (fun i ↦ q i) (fun i ↦ Rat.cast_pow _ _) hc
  · rintro ⟨_, _, G, hg, hf⟩
    exact hf.sound hn hg.real

/-- At fixed data, the obstruction to deleting positions is complete.
There is no constraint that the leading power be fixed. -/
theorem Meets.failure {G : Grid ℝ (n - 2) r} (h : Meets G S) (hn : 2 ≤ n)
    (hg : G.Regular) : RawFailsAt S := by
  obtain ⟨K, hk, ht⟩ := (realized_iff hg.2.2.1).mpr h
  obtain ⟨hs, hneg⟩ := hk.sound hn hg
  exact ⟨K, hs, ht, fun hsol ↦ Witness.not_tests hs hsol hneg⟩

/-- Quantification over grids eliminates all endpoint variables.
The two finite lists of physical positions must meet every obstruction
on their respective axes for one and the same rational grid. -/
theorem failure_iff (hn : 2 ≤ n) :
    RawFailsAt S ↔ ∃ r : ℕ, r ≤ n + 1 ∧
      ∃ G : Grid ℚ (n - 2) r, G.Regular ∧ Meets G.real S := by
  constructor
  · rintro ⟨K, hs, ht, hf⟩
    obtain ⟨J, hj, hu, hneg⟩ := RawBox.outer_negative (by omega) hs hf
    obtain ⟨r, hr, G, hg, h⟩ := (fixed_iff hn).mp ⟨hj, hneg⟩
    exact ⟨r, hr, G, hg, (realized_iff hg.real.2.2.1).mp
      ⟨J, h, fun i ↦ (hu i).trans (ht i)⟩⟩
  · rintro ⟨_, _, G, hg, h⟩
    exact h.failure hn hg.real

/-- When the grid has a least support, its supersets all work at the
same nodes, separators, and weights, including supersets opening the leader. -/
theorem Least.classify {G : Grid ℝ (n - 2) r} {T : Finset (Fin (n + 1))}
    (h : Least G S) (hn : 2 ≤ n) :
    (Meets G T ↔ S ⊆ T) ∧ (S ⊆ T → RawFailsAt T) := by
  have he : Meets G T ↔ S ⊆ T := (realized_iff h.1.2.2.1).symm.trans h.iff_subset
  exact ⟨he, fun ht ↦ (he.mpr ht).failure hn h.1⟩

end SPR.General.Split
