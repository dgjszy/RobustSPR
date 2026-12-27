import SPR.General.Cover.Rational

/-!
# Uniform solutions after shrinking any single active interval

For a prescribed fraction below one, any failing support admits a
rational strictly excluded example and four rational polynomials.
Every subbox losing the specified portion of one active interval has
one of these four as a common, exact-degree, strict numerator.
-/

namespace SPR.General.Cover

open WideBoxes Set Polynomial

variable {n : ℕ} {K : RawBox n} {S : Finset (Fin (n + 1))} {θ : ℝ}

noncomputable section

/-- Four fixed rational polynomials. The label may depend on the subbox
but is chosen before the denominator and before the frequency. -/
def Four (K : RawBox n) (θ : ℝ) : Prop :=
  ∃ b : Label → Fin (n + 1) → ℚ,
    (∀ g, (polynomial (fun i ↦ (b g i : ℝ))).natDegree = n) ∧
    ∀ J : RawBox n, Narrow K J θ → ∃ g, ∀ a, J.Contains a → ∀ w : ℝ,
      0 < ratioRe a (polynomial (fun i ↦ (b g i : ℝ))) w

/-- Convert compact tests to the original all-frequency requirement. -/
theorem four_of_patches (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (b : Label → Fin (n + 1) → ℚ)
    (hb : ∀ g, Pass K S ((1 - θ) / 2) g (fun i ↦ b g i)) : Four K θ := by
  refine ⟨b, fun g ↦ polynomial_degree _ (hb g).1.ne', fun J hj ↦ ?_⟩
  obtain ⟨g, hg⟩ := hj.one_label ht
  have hjs : J.Stable := by
    intro a ha
    exact hs a ⟨ha.1, fun i ↦ ⟨(hj.1 i).1.trans (ha.2 i).1, (ha.2 i).2.trans (hj.1 i).2⟩⟩
  have hsub : J.rows ⊆ tests K S ((1 - θ) / 2) g := by
    rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
    obtain ⟨z, hz, he⟩ := hg q hq
    refine ⟨(z, x), ⟨hz, hx⟩, ?_⟩
    change compactRow (n := n) (polynomial (mix K z)) x = compactRow (polynomial q) x
    rw [he]
  exact ⟨g, (J.solution_of_rows hjs _ (fun r hr ↦ (hb g).2 r (hsub hr))).2⟩

/-- The full box even excludes all nonzero weak numerators, while the
four rational polynomials suffice uniformly for the indicated subboxes. -/
theorem four (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hr : ∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) (hn : K.NegativeTests)
    (hθ : θ < 1) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      (∀ i, ∃ l u : ℚ, J.lower i = l ∧ J.upper i = u) ∧ J.NegativeTests ∧ Four J θ := by
  obtain ⟨J, hj, ha, hq, hneg, b, hb⟩ := rational_patches hs ht hr hn
    (show 0 < (1 - θ) / 2 by linarith)
  exact ⟨J, hj, ha, hq, hneg, four_of_patches hj ha b hb⟩

theorem Four.solved {J : RawBox n} (h : Four K θ) (hj : Narrow K J θ) : J.Solved := by
  obtain ⟨b, hd, hb⟩ := h
  obtain ⟨g, hg⟩ := hb J hj
  exact ⟨_, hd g, hg⟩

end

end SPR.General.Cover
