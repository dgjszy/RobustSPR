import SPR.N5.FixedFirst.Positions

/-!
# The high - frequency quintic obstruction

Reflect the denominator and numerator in degree five. A quartic gives a
quintic with zero constant, and a nonzero test with zero constant gives
a nonzero quartic. All negative tests can be kept away from frequency zero.
-/

namespace SPR.N5.FixedFirst

open Polynomial General General.WideBoxes

variable {K : RawBox 5}

/-- Powers 1, 4, and 5 are forced for a failure at the high end. -/
theorem required_high (hs : K.Stable)
    (hf : ¬ ∃ b : ℝ[X], b.natDegree = 5 ∧ b.coeff 0 = 0 ∧
      ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < ratioRe a b w) :
    K.lower 1 < K.upper 1 ∧ K.lower 4 < K.upper 4 ∧ K.lower 5 < K.upper 5 := by
  have h : ¬ ∃ b : ℝ[X], b.natDegree = 4 ∧
      ∀ a, K.flip.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
    rintro ⟨b, hd, hb⟩
    have ha := K.flip.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.flip.ordered i⟩)
    have hp := RawBox.zero_pos ha (hb _ ha 0)
    have hdeg : (reflect 5 b).natDegree = 5 := RawBox.reflected_degree (by omega) hp.ne'
    apply hf
    refine ⟨_, hdeg, ?_, fun a hmem w hw ↦ ?_⟩
    · rw [coeff_reflect, revAt_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [RawBox.ratio_flip hmem.1.le hdeg.le hw, reflect_reflect]
      exact hb _ (RawBox.mem_flip hmem) _
  obtain ⟨h₀, h₁, h₄⟩ := required (RawBox.stable_flip hs) h
  exact ⟨h₄, h₁, h₀⟩

private theorem reflect_proper {b : ℝ[X]} (hb : b ≠ 0) (hd : b.natDegree ≤ 5)
    (h₀ : b.coeff 0 = 0) :
    reflect 5 b ≠ 0 ∧ (reflect 5 b).natDegree ≤ 4 := by
  have he : reflect 5 b ≠ 0 := by
    intro h
    apply hb
    have h₁ : reflect 5 (reflect 5 b) = b := reflect_reflect
    simpa [h] using h₁.symm
  have hle : (reflect 5 b).natDegree ≤ 5 := natDegree_reflect_le.trans (max_le le_rfl hd)
  refine ⟨he, ?_⟩
  by_contra! h
  have hdeg : (reflect 5 b).natDegree = 5 := by omega
  have ht := leadingCoeff_ne_zero.mpr he
  rw [leadingCoeff, hdeg, coeff_reflect, revAt_le le_rfl, Nat.sub_self, h₀] at ht
  exact ht rfl

/-- Every permitted high support realizes strict exclusion of all the zero-constant tests. -/
theorem realize_high (S : Finset (Fin 6)) (hs : 1 ∈ S ∧ 4 ∈ S ∧ 5 ∈ S) :
    ∃ J : RawBox 5, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 5 → b.coeff 0 = 0 →
        ∃ a, J.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0 := by
  let T : Finset (Fin 6) := Finset.univ.filter (fun i ↦ i.rev ∈ S)
  have hm (i) : i ∈ T ↔ i.rev ∈ S := by simp [T]
  obtain ⟨K, hk, hp, hn⟩ := realize T ⟨(hm 0).mpr hs.2.2, (hm 1).mpr hs.2.1, (hm 4).mpr hs.1⟩
  refine ⟨K.flip, RawBox.stable_flip hk, fun i ↦ ?_, fun b hb hd h₀ ↦ ?_⟩
  · simpa only [RawBox.flip, hm, Fin.rev_rev] using hp i.rev
  obtain ⟨he, he'⟩ := reflect_proper hb hd h₀
  obtain ⟨a, ha, w, hw, hx⟩ := hn _ he he'
  rw [RawBox.ratio_flip ha.1.le (he'.trans (by decide : 4 ≤ 5)) hw.ne', reflect_reflect] at hx
  exact ⟨_, RawBox.mem_flip ha, _, neg_ne_zero.mpr (inv_ne_zero hw.ne'), hx⟩

end SPR.N5.FixedFirst
