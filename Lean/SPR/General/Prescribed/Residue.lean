import SPR.General.Prescribed.Linear

/-!
# Cancellation by the sign at a prescribed pole

All admissible numerators on a failed box have the same nonzero sign
at the fixed pole. If both relaxed directions exist but the box fails,
that sign is positive, independently of the prescribed pole.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n : ℕ} {K : RawBox n} {r : ℝ} {f g : ℝ[X]}

/-- A zero at the pole eliminates the factor. A degree drop after
a positive combination causes no problem for the original test. -/
theorem remove (hr : 0 < r) (hs : K.Stable) (hd : f.natDegree ≤ n + 1)
    (hp : ∀ a, K.Contains a → ∀ w, 0 < ratioRe ((X + C r) * a) f w)
    (hz : f.eval (-r) = 0) : K.Solved := by
  obtain ⟨b, hb⟩ := dvd_iff_isRoot.mpr (show f.IsRoot (-r) from hz)
  rw [map_neg, sub_neg_eq_add] at hb
  have hn : b ≠ 0 := by
    intro he
    have h := hp _ (K.corner_contains 0) 0
    simp [ratioRe, hb, he] at h
  rw [hb, natDegree_mul (FixedFactor.nz (factor_stable hr)) hn, natDegree_X_add_C] at hd
  refine RawBox.solved_of_finite hs (b := b) (by omega) ?_
  intro a ha w
  have h := hp _ ha w
  have hv := Segment.value_ne_zero (factor_stable hr) (z := axis w) (by simp [axis])
  change 0 < (Segment.value f (axis w) / Segment.value ((X + C r) * a) (axis w)).re at h
  have mul (p : ℝ[X]) : Segment.value ((X + C r) * p) (axis w) =
      Segment.value (X + C r) (axis w) * Segment.value p (axis w) := eval₂_mul ..
  rw [hb, mul, mul, mul_div_mul_left _ _ hv] at h
  exact h

theorem opposite (hr : 0 < r) (hs : K.Stable) (hf : Works K r f) (hg : Works K r g)
    (hp : 0 < f.eval (-r)) (hn : g.eval (-r) ≤ 0) : K.Solved := by
  let c := -g.eval (-r) / f.eval (-r)
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr hn) hp.le
  apply remove hr hs (f := g + C c * f)
  · exact natDegree_add_le _ _ |>.trans
      (max_le hg.1.le ((natDegree_C_mul_le ..).trans hf.1.le))
  · intro a ha w
    let b := (X + C r) * a
    have hh : ratioRe b (g + C c * f) w = ratioRe b g w + c * ratioRe b f w := by
      simp only [ratioRe, eval₂_add, eval₂_mul, eval₂_C, Complex.coe_algebraMap, add_div,
        mul_div_assoc, Complex.add_re, Complex.re_ofReal_mul]
    rw [hh]
    exact add_pos_of_pos_of_nonneg (hg.2 _ ha _) (mul_nonneg hc (hf.2 _ ha _).le)
  · rw [eval_add, eval_mul, eval_C, show c * f.eval (-r) = -g.eval (-r) from
      div_mul_cancel₀ _ hp.ne', add_neg_cancel]

theorem sign_of_apart (hr : 0 < r) (hs : K.Stable) (hi : K.Incompatible) (hf : Works K r f) :
    0 < f.eval (-r) := by
  obtain ⟨g, hg, hp⟩ := positive_of_apart hr hs hi
  exact lt_of_not_ge fun hn ↦ hi.failed hs (opposite hr hs hg hf hp hn)

/-- When both one-degree relaxations are feasible, a prescribed real
pole always works. A single nonpositive value at it decides the original problem. -/
theorem signed_criterion (hr : 0 < r) (hs : K.Stable)
    (h : K.Solved ∨ K.Incompatible) :
    FixedFactor.Solved K (X + C r) ∧
      (K.Solved ↔ ∃ f, Works K r f ∧ f.eval (-r) ≤ 0) := by
  rcases h with h | h
  · obtain ⟨f, hf, hn⟩ := negative_of_solved hr hs h
    exact ⟨linear_iff.mpr ⟨_, hf⟩, iff_of_true h ⟨_, hf, hn.le⟩⟩
  · obtain ⟨f, hf, hp⟩ := positive_of_apart hr hs h
    exact ⟨linear_iff.mpr ⟨_, hf⟩, iff_of_false (h.failed hs)
      (fun ⟨_, hg, hn⟩ ↦ (sign_of_apart hr hs h hg).not_ge hn)⟩

end

end SPR.General.Prescribed
