import SPR.General.Lift.Block

/-!
# One indefinitely extendible raw counterexample

Once the extra high degree is excluded, a degree two above the source
does not help. The comparison with the monic denominator X²p forces
the highest coefficient to vanish. Each new fixed positive coefficient
can therefore be chosen arbitrarily small, without revisiting any
previous choice.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {K : RawBox n}

/-- A weak pairing at two extra degrees forces a nonpositive last coefficient.
This also applies when the candidate is restricted to a closed coefficient cone. -/
theorem high_nonpos {g : ℝ[X]} (hd : g.natDegree ≤ n + 2)
    (h : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a g w) :
    g.coeff (n + 2) ≤ 0 := by
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨p, hp, r, hr, he⟩ := K.projective_of_contains ha
  have hw (w : ℝ) : 0 ≤ Segment.pairing p g w := by
    have hv := h _ ha w
    rw [he] at hv
    have eq : Segment.pairing (C r * p) g w = r * Segment.pairing p g w := by
      simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
      ring
    rw [eq] at hv
    exact nonneg_of_mul_nonneg_right hv hr
  let a := X * (X * p)
  have hm : a.Monic := monic_X.mul (monic_X.mul hp.1)
  have hda : a.natDegree = n + 2 := by
    unfold a
    rw [natDegree_X_mul (monic_X.mul hp.1).ne_zero, natDegree_X_mul hp.1.ne_zero, hp.2.1]
  have hg : (-g).natDegree ≤ n + 2 := by simpa using hd
  have hweak (w : ℝ) (_ : 0 < w) : 0 ≤ ratioRe a (-g) w := by
    have hpair : Segment.pairing a (-g) w = w^2 * Segment.pairing p g w := by
      have hn : Segment.pairing a (-g) w = -Segment.pairing a g w := by
        simp [Segment.pairing, Segment.value]
      rw [hn, show a = X * (X * p) from rfl, Pole.pair_double, neg_mul, neg_neg]
    change 0 ≤ (Segment.value (-g) _ / Segment.value a _).re
    rw [Segment.real_ratio, hpair]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hw w)) (Complex.normSq_nonneg _)
  simpa using weak_top_nonneg hm hda hg hweak

theorem Blocks.extra (hk : K.Blocks (n + 1)) : K.Blocks (n + 2) := by
  intro g hg hd hnn
  by_contra! h
  have htop := le_antisymm (high_nonpos hd h) (hnn _)
  have hdeg : g.natDegree ≤ n + 1 := by
    by_contra! hgt
    have he : g.natDegree = n + 2 := by omega
    exact leadingCoeff_ne_zero.mpr hg (by rw [leadingCoeff, he, htop])
  obtain ⟨a, ha, w, hw⟩ := hk g hg hdeg hnn
  exact hw.not_ge (h a ha w)

/-- The same one-extra-degree obstruction persists at the new order. -/
theorem Blocks.small_step (hk : K.Blocks (n + 1)) (hs : K.Stable) {u : ℝ} (hu : 0 < u) :
    ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u ∧
      (K.extend δ hd).Stable ∧ (K.extend δ hd).Blocks (n + 2) := by
  obtain ⟨r, hr, hcut⟩ := hk.extra.extend hs
  have hp := lt_min hu hr
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (half_lt_self hp)
  exact ⟨_, half_pos hp, h₁, hcut _ (half_pos hp) h₂⟩

/-- All finite prefixes of a single sequence work simultaneously.
Each additional coefficient is bounded by a prescribed positive cap. -/
theorem Blocks.sequence (hk : K.Blocks (n + 1)) (hs : K.Stable)
    {u : ℕ → ℝ} (hu : ∀ m, 0 < u m) :
    ∃ J : ∀ m : ℕ, RawBox (n + m), J 0 = K ∧
      (∀ m, (J m).Stable ∧ (J m).Blocks (n + m + 1) ∧ ¬ (J m).Solved) ∧
      ∀ m, ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u m ∧ J (m + 1) = (J m).extend δ hd := by
  let U (m : ℕ) := {A : RawBox (n + m) // A.Stable ∧ A.Blocks (n + m + 1)}
  have step (m : ℕ) (A : U m) :
      ∃ B : U (m + 1), ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u m ∧ B.val = A.val.extend δ hd := by
    obtain ⟨δ, hd, hb, he⟩ := A.property.2.small_step A.property.1 (hu m)
    exact ⟨⟨_, he⟩, δ, hd, hb, rfl⟩
  choose f hf using step
  let seq : ∀ m, U m := Nat.rec (motive := U) ⟨K, hs, hk⟩ f
  refine ⟨fun m ↦ (seq m).val, rfl, fun m ↦ ?_, fun m ↦ hf m (seq m)⟩
  obtain ⟨hs', hk'⟩ := (seq m).property
  exact ⟨hs', hk', hk'.failed (Nat.le_succ _) hs'⟩

end SPR.General.WideBoxes.RawBox
