import SPR.N5.FixedFirst.Quartic
import SPR.N5.Block.Minimum
import SPR.General.Witness.OpenAxis

/-!
# Exact supports of the lower quintic obstruction

Fixing any of the three entries 0, 1, 4 gives a strict quartic. Conversely
a small stable expansion of the six - row example introduces exactly the
requested additional widths and retains all its negative tests.
-/

namespace SPR.N5.FixedFirst

open Polynomial General General.WideBoxes

variable {K : RawBox 5}

/-- Fixing the linear coefficient permits a strict quartic and a uniform
restoration of just the leading term. -/
theorem strict (hs : K.Stable) (hf : K.lower 1 = K.upper 1) :
    ∃ b : ℝ[X], b.natDegree = 4 ∧
      (∀ a, K.Contains a → a.coeff 5 * b.coeff 3 < a.coeff 4 * b.coeff 4 ∧
        ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e * X^5).natDegree = 5 ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^5) w := by
  obtain ⟨S⟩ := Proper.cuts hs
  have h := degree S hf
  have ht := fun a ha ↦ works S hf hs (a := a) ha
  exact ⟨quartic S hf, h, fun a ha ↦ ⟨leading S hf ha, ht a ha⟩,
    RawBox.pad_leading hs (by omega) ht⟩

/-- Necessity even if only strict proper synthesis is excluded. -/
theorem required (hs : K.Stable)
    (hf : ¬ ∃ b : ℝ[X], b.natDegree = 4 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) :
    K.lower 0 < K.upper 0 ∧ K.lower 1 < K.upper 1 ∧ K.lower 4 < K.upper 4 := by
  obtain ⟨h₀, h₄, _⟩ := Block.necessary hs hf
  refine ⟨h₀, (K.ordered 1).lt_of_ne ?_, h₄⟩
  intro h
  obtain ⟨b, hd, hb, _⟩ := strict hs h
  exact hf ⟨b, hd, fun a ha ↦ (hb a ha).2⟩

private theorem negative (b : ℝ[X]) (hb : b ≠ 0) (hd : b.natDegree ≤ 4) :
    ∃ a, Block.box.Contains a ∧ ∃ w : ℝ, 0 < w ∧ ratioRe a b w < 0 := by
  have h : ∃ a, Block.box.Contains a ∧ ∃ w : ℝ, Segment.pairing a b w < 0 := by
    by_contra! h
    exact hb (Block.trivial hd h)
  obtain ⟨a, ha, w, hw⟩ := h
  obtain ⟨i, q, hq, hneg⟩ := RawBox.rational_corner ha hw
  have hi := Block.box.corner_contains i
  refine ⟨_, hi, q, by exact_mod_cast hq, ?_⟩
  change (Segment.value b (Complex.I * (q : ℝ)) /
    Segment.value (Block.box.corner i) (Complex.I * (q : ℝ))).re < 0
  rw [Segment.real_ratio]
  exact div_neg_of_neg_of_pos hneg (Complex.normSq_pos.mpr
    (Segment.value_ne_zero (Block.stable _ hi) (by simp)))

/-- Adding any specified widths retains the exclusion at positive physical tests. -/
theorem realize (S : Finset (Fin 6)) (hs : 0 ∈ S ∧ 1 ∈ S ∧ 4 ∈ S) :
    ∃ J : RawBox 5, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 4 →
        ∃ a, J.Contains a ∧ ∃ w : ℝ, 0 < w ∧ ratioRe a b w < 0 := by
  obtain ⟨δ, hδ, hroom⟩ := Block.box.upper_room Block.stable
  let J : RawBox 5 := {
    lower := Block.box.lower
    upper := fun i ↦ if i ∈ S then Block.box.upper i + δ else Block.box.upper i
    positive := Block.box.positive
    ordered := fun i ↦ by split <;> linarith only [hδ, Block.box.ordered i] }
  refine ⟨J, J.stable_iff_chart.mpr ?_, ?_, ?_⟩
  · intro x hx
    apply hroom x hx.1
    intro i
    have hi := hx.2 i
    simp only [J] at hi
    split_ifs at hi <;> linarith only [hi, hδ]
  · intro i
    by_cases hi : i ∈ S
    · have hw : Block.box.lower i < Block.box.upper i + δ := by
        linarith only [hδ, Block.box.ordered i]
      simp [J, hi, hw]
    · have hh : i ∉ ({0, 1, 4} : Finset (Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl) <;> exact hi (by tauto)
      simp [J, hi, Block.support i, hh]
  · intro b hb hd
    obtain ⟨a, ha, hw⟩ := negative b hb hd
    refine ⟨a, ⟨ha.1, fun i ↦ ⟨(ha.2 i).1, ?_⟩⟩, hw⟩
    simp only [J]
    split <;> linarith only [hδ, (ha.2 i).2]

end SPR.N5.FixedFirst
