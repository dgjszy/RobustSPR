import SPR.General.Marginals.Recovery
import SPR.General.Marginals.Examples

/-!
# A unique critical spread at fixed monic marginals

Different raw boxes can represent the same normalized family. We compare
their dimensionless spreads directly. The sharp transition remains valid
at maximal spread where some of the lower intervals may collapse.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {K J : RawBox n}

theorem spread_pos (K : RawBox n) : 0 < K.spread := zero_lt_one.trans_le K.spread_one_le

theorem stable_of_spread (he : K.envelope = J.envelope) (ht : K.spread ≤ J.spread)
    (hs : K.Stable) : J.Stable :=
  J.stable_iff_projective.mpr fun p hp ↦
    K.stable_iff_projective.mp hs p (projective_antitone he ht hp)

theorem negative_of_spread (he : K.envelope = J.envelope) (ht : K.spread ≤ J.spread)
    (h : J.NegativeTests) : K.NegativeTests := by
  intro b hb hd
  obtain ⟨a, ha, w, hw⟩ := h b hb hd
  obtain ⟨p, hp, u, hu, rfl⟩ := J.projective_of_contains ha
  obtain ⟨_, _, r, hr, hk⟩ := (K.projective_iff p).mp (projective_antitone he ht hp)
  refine ⟨_, hk, w, ?_⟩
  rw [pairing_scale] at hw ⊢
  exact mul_neg_of_pos_of_neg hr (neg_of_mul_neg_right hw hu.le)

private theorem factor_of_strict {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i : Fin n, r * K.spread * K.envelope.lower i < K.envelope.upper i) :
    K.Admissible r := by
  refine ⟨hr, fun j hj ↦ ?_⟩
  induction j using Fin.lastCases with
  | last => exact (hj rfl).elim
  | cast i =>
    have hx := h i
    rw [mul_assoc, spread_times_lower, ← mul_div_assoc] at hx
    exact (div_lt_div_iff_of_pos_right (K.positive (Fin.last n))).mp hx

/-- If the target already has a frozen lower coefficient, first tighten
by a strictly intermediate factor and transfer the resulting solution. -/
theorem Critical.above (hc : K.Critical) (hs : K.Stable)
    (he : K.envelope = J.envelope) (ht : K.spread < J.spread) : J.Solved := by
  have hn : 3 ≤ n := by
    let S := Finset.univ.filter fun i ↦ K.lower i < K.upper i
    have hfail : RawFailsAt S := ⟨K, hs, by simp [S], hc.1⟩
    exact hfail.necessary.1
  obtain ⟨r, hr, hr'⟩ := exists_between ((one_lt_div K.spread_pos).mpr ht)
  have hlt := (lt_div_iff₀ K.spread_pos).mp hr'
  have ha : K.Admissible r := by
    apply factor_of_strict hr.le
    intro i
    rw [he]
    exact (mul_lt_mul_of_pos_right hlt (J.lower_pos i)).trans_le (J.spread_bound i)
  exact solved_of_spread ((envelope_tighten ha).trans he)
    ((spread_tighten ha).trans_lt hlt).le (hc.tighten_solved hs hn hr ha)

/-- At the same normalized marginals the sign of the spread difference
completely decides each stable input relative to a critical one. -/
theorem Critical.classify (hc : K.Critical) (hs : K.Stable)
    (he : K.envelope = J.envelope) (hj : J.Stable) :
    (J.Solved ↔ K.spread < J.spread) ∧ (J.NegativeTests ↔ J.spread < K.spread) := by
  constructor
  · exact ⟨fun h ↦ lt_of_not_ge fun hle ↦ hc.1 (solved_of_spread he.symm hle h),
      hc.above hs he⟩
  · constructor
    · exact fun h ↦ lt_of_not_ge fun hle ↦ hc.2 (negative_of_spread he hle h)
    · intro hlt
      by_contra ht
      have hf : ¬ J.Solved := fun h ↦ hc.1 (solved_of_spread he.symm hlt.le h)
      have hc' : J.Critical := ⟨hf, ht⟩
      exact hc.1 (hc'.above hj he.symm hlt)

/-- When both end behaviors occur on full inputs, a full critical input
exists between them. The classification includes all stable inputs with
those marginals, even those with a different support. -/
theorem Opposite.threshold (h : K.Opposite J) :
    ∃ A : RawBox n, A.Stable ∧ A.Critical ∧ A.envelope = K.envelope ∧
      (∀ i, A.lower i < A.upper i) ∧ K.spread < A.spread ∧ A.spread < J.spread ∧
      ∀ B : RawBox n, B.envelope = K.envelope → B.Stable →
        (B.Solved ↔ A.spread < B.spread) ∧ (B.NegativeTests ↔ B.spread < A.spread) := by
  let R := J.spread / K.spread
  have hR : 1 < R := (one_lt_div K.spread_pos).mpr h.less
  have he : R * K.spread = J.spread := div_mul_cancel₀ _ K.spread_pos.ne'
  have ha : K.Admissible R := by
    apply factor_of_strict hR.le
    intro i
    rw [he, h.same, spread_times_lower]
    exact (div_lt_div_iff_of_pos_right (J.positive (Fin.last n))).mpr (h.fullB _)
  let I := Icc (1 : ℝ) R
  let ok (r : I) := ha.down r.property
  let F (r : I) := K.tighten r.val (ok r)
  have hen (r : I) : (F r).envelope = K.envelope := envelope_tighten (ok r)
  have hs (r : I) : (F r).Stable := stable_tighten h.stableA (ok r)
  obtain ⟨hl, hu⟩ := continuous_tighten (H := fun _ : I ↦ K) (f := Subtype.val)
    ok continuous_subtype_val continuous_const continuous_const
  let a : I := ⟨1, le_rfl, hR.le⟩
  let b : I := ⟨R, hR.le, le_rfl⟩
  have hf : ¬ (F a).Solved := by simpa [a, F] using h.failed
  have ht : (F b).Solved := by
    apply solved_of_spread (h.same.symm.trans (hen b).symm) _ h.solved
    exact ((spread_tighten (ok b)).trans he).ge
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨r, hf', hw⟩ := Witness.boundary hs hl hu ht hf
  have hc : (F r).Critical := ⟨hf', hw⟩
  have h₀ := (hc.classify (hs r) (hen r) h.stableA).2.mp h.tests
  have h₁ := (hc.classify (hs r) ((hen r).trans h.same) h.stableB).1.mp h.solved
  have hr : 1 < r.val := by
    have hh : K.spread < r.val * K.spread := h₀.trans_eq (spread_tighten (ok r))
    exact lt_of_not_ge fun hle ↦ hh.not_ge (mul_le_of_le_one_left K.spread_pos.le hle)
  exact ⟨_, hs r, hc, hen r, tighten_full (ok r) hr, h₀, h₁, fun _ he' hs' ↦
    hc.classify (hs r) ((hen r).trans he'.symm) hs'⟩

end SPR.General.WideBoxes.RawBox
