import SPR.General.Witness.Frontier
import Mathlib.Topology.UnitInterval

/-!
# Critical failures on exactly the prescribed support

Keep every lower endpoint and grow only the upper endpoints. The first
failure on this path retains all active indices, all the original frozen
values and the full stability assumption. Every proper subbox succeeds,
including a slice at either endpoint of any moving coefficient.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {K : RawBox n}

noncomputable section

/-- The exact nested path from the lower vertex to the full input. -/
def cut (K : RawBox n) (t : unitInterval) : RawBox n where
  lower := K.lower
  upper i := K.lower i + t.val * (K.upper i - K.lower i)
  positive := K.positive
  ordered i := le_add_of_nonneg_right
    (mul_nonneg t.property.1 (sub_nonneg.mpr (K.ordered i)))

@[simp] theorem cut_one (K : RawBox n) : K.cut 1 = K := by
  simp [cut]

theorem cut_stable (hs : K.Stable) (t : unitInterval) : (K.cut t).Stable := by
  intro a ha
  apply hs
  refine ⟨ha.1, fun i ↦ ⟨(ha.2 i).1, (ha.2 i).2.trans ?_⟩⟩
  have h := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr (K.ordered i))
  simp only [cut]
  linarith

theorem cut_zero (hs : K.Stable) : (K.cut 0).Solved := by
  let a := polynomial K.lower
  have ha : K.Contains a := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  refine ⟨a, ha.1, fun p hp w ↦ ?_⟩
  have he : p = a := by
    let v : RowSpace n := fun i ↦ p.coeff i
    have hv : numeratorPoly v = p := numeratorPoly_eq_of_degree hp.1.le
    have h : v = K.lower := by
      funext i
      exact (le_antisymm (by simpa [cut, v] using (hp.2 i).2) (hp.2 i).1)
    rw [← hv, h]
  rw [he]
  change 0 < (Segment.value a (axis w) / Segment.value a (axis w)).re
  rw [div_self (Segment.value_ne_zero (hs a ha) (by simp [axis]))]
  simp

theorem cut_support {t : unitInterval} (ht : 0 < t) (i : Fin (n + 1)) :
    (K.cut t).lower i < (K.cut t).upper i ↔ K.lower i < K.upper i := by
  have h : 0 < t.val := ht
  simp only [cut, lt_add_iff_pos_right, mul_pos_iff_of_pos_left h, sub_pos]

theorem cut_proper (hs : K.Stable) (hf : ¬ K.Solved)
    (r t : unitInterval) (hrt : r < t) : (K.cut r).Proper (K.cut t) := by
  have hn : 1 ≤ n := by
    by_contra! h
    have he : n = 0 := by omega
    subst n
    exact hf (K.constant_solution hs)
  obtain ⟨⟨i, _, hi⟩, _⟩ := both_parities hn hs hf
  constructor
  · intro j
    exact ⟨le_rfl, add_le_add_right
      (mul_le_mul_of_nonneg_right (show r.val ≤ t.val from hrt.le)
        (sub_nonneg.mpr (K.ordered j))) _⟩
  · exact ⟨i, Or.inr (add_lt_add_right
      (mul_lt_mul_of_pos_right (show r.val < t.val from hrt) (sub_pos.mpr hi)) _)⟩

/-- Critical means failed in the original problem, yet a nonzero weak
numerator of degree at most n still exists. -/
def Critical (K : RawBox n) : Prop := ¬ K.Solved ∧ ¬ K.NegativeTests

theorem Critical.weak (hc : K.Critical) :
    ∃ b : ℝ[X], b ≠ 0 ∧ b.natDegree ≤ n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w := by
  have h := hc.2
  unfold NegativeTests at h
  push Not at h
  exact h

/-- A single real threshold on the upper-endpoint path, with the exact
distinction between strict success, critical failure and strict exclusion. -/
theorem cut_threshold (hs : K.Stable) (hf : ¬ K.Solved) :
    ∃ c : unitInterval, 0 < c ∧ (K.cut c).Critical ∧
      (∀ t, (K.cut t).Solved ↔ t < c) ∧ (∀ t, (K.cut t).NegativeTests ↔ c < t) := by
  have hl : Continuous (fun t ↦ (K.cut t).lower) := continuous_const
  have hu : Continuous (fun t ↦ (K.cut t).upper) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  have he : ¬ (K.cut 1).Solved := by rwa [cut_one]
  obtain ⟨c, hc, _, h₀, h₁⟩ :=
    Witness.crossing (cut_stable hs) hl hu (cut_proper hs hf) (cut_zero hs) he
  exact ⟨c, hc, ⟨mt (h₀ c).mp (lt_irrefl _), mt (h₁ c).mp (lt_irrefl _)⟩, h₀, h₁⟩

/-- A strict finite certificate exists on this very box precisely when
some strictly smaller independent closed box has already failed. -/
theorem proper_failure_iff (hs : K.Stable) :
    (∃ J, Proper J K ∧ ¬ J.Solved) ↔ Witness.StrictObstruction K := by
  rw [← Witness.strict_iff hs]
  constructor
  · rintro ⟨J, h, hf⟩
    exact h.negative hs hf
  · intro ht
    have hf : ¬ K.Solved := fun h ↦ Witness.not_tests hs h ht
    obtain ⟨c, _, hc, _, hneg⟩ := cut_threshold hs hf
    have hlt := (hneg 1).mp (by rwa [cut_one])
    have hp := cut_proper hs hf c 1 hlt
    rw [cut_one] at hp
    exact ⟨_, hp, hc.1⟩

end

end SPR.General.WideBoxes.RawBox

namespace SPR.General

open WideBoxes

/-- Each failing support admits a stable example with every proper subbox
solvable. At the critical value the full input has no strict solution. -/
theorem RawFailsAt.minimal {n : ℕ} {S : Finset (Fin (n + 1))} (h : RawFailsAt S) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧ J.Critical ∧
      ∀ K, RawBox.Proper K J → K.Solved := by
  obtain ⟨K, hs, hS, hf⟩ := h
  obtain ⟨c, hc, hcrit, _⟩ := RawBox.cut_threshold hs hf
  have hj := RawBox.cut_stable hs c
  exact ⟨K.cut c, hj, fun i ↦ (RawBox.cut_support hc i).trans (hS i), hcrit,
    fun _ hi ↦ hi.inner_solved hj hcrit.2⟩

end SPR.General
