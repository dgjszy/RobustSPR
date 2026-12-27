import SPR.General.Marginals.Counting

/-!
# Trading a single lower interval for a leading interval

Start with a failed monic full box which succeeds after increasing the
spread at fixed marginals. Slightly reduce one of its upper endpoints
and freeze that same coordinate in the solved input. The two resulting
boxes have identical normalized bounds and exactly n moving powers.
-/

namespace SPR.General.WideBoxes.RawBox

open Set

variable {n : ℕ} {K J : RawBox n} {r R : ℝ}

noncomputable section

/-- Set the leader to one and allow the marginal intervals independently. -/
def independent (K : RawBox n) : RawBox n where
  lower := Fin.snoc K.envelope.lower (1 : ℝ)
  upper := Fin.snoc K.envelope.upper (1 : ℝ)
  positive i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using K.lower_pos j
  ordered i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using K.envelope.ordered j

@[simp] theorem envelope_independent (K : RawBox n) :
    K.independent.envelope = K.envelope := by
  simp [envelope, independent]

@[simp] theorem spread_independent (K : RawBox n) : K.independent.spread = 1 := by
  simp [spread, independent]

theorem Opposite.initial (h : K.Opposite J) (he : K.envelope.Stable) :
    K.independent.Stable ∧ K.independent.NegativeTests ∧
      ∃ h' : K.independent.Admissible J.spread,
        (K.independent.tighten J.spread h').Solved := by
  have hs : K.independent.Stable := by
    apply K.independent.stable_iff_projective.mpr
    intro p hp
    exact he p (by simpa only [envelope_independent] using envelope_mem hp)
  have ht := negative_of_spread (envelope_independent K)
    (by simpa only [spread_independent] using K.spread_one_le) h.tests
  have h' : K.independent.Admissible J.spread := by
    refine ⟨J.spread_one_le, fun i hi ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast j =>
      simp only [independent, Fin.snoc_castSucc, h.same, spread_times_lower]
      exact (div_lt_div_iff_of_pos_right (J.positive (Fin.last n))).mpr (h.fullB _)
  refine ⟨hs, ht, h', solved_of_spread ?_ ?_ h.solved⟩
  · rw [envelope_tighten, envelope_independent, h.same]
  · rw [spread_tighten, spread_independent, mul_one]

/-- Reduce one upper endpoint to x. -/
def pinch (K : RawBox n) (i : Fin (n + 1)) (x : ℝ) (hx : K.lower i ≤ x) : RawBox n where
  lower := K.lower
  upper j := if j = i then x else K.upper j
  positive := K.positive
  ordered j := by
    split
    · next he => rwa [he]
    · exact K.ordered j

theorem pinch_mem {i : Fin (n + 1)} {x : ℝ} {hx : K.lower i ≤ x} (hu : x ≤ K.upper i)
    {a} (ha : (K.pinch i x hx).Contains a) : K.Contains a := by
  refine ⟨ha.1, fun j ↦ ⟨(ha.2 j).1, (ha.2 j).2.trans ?_⟩⟩
  by_cases he : j = i
  · simpa [pinch, he] using hu
  · simp [pinch, he]

private theorem select_index (hn : 1 ≤ n) (hs : K.Stable) (ht : K.NegativeTests)
    (h : K.Admissible R) :
    ∃ (i : Fin (n + 1)) (r : ℝ), i ≠ Fin.last n ∧ R < r ∧ K.Admissible r ∧
      ∃ t : unitInterval, (K.cut t).NegativeTests ∧ (K.cut t).upper i < r * K.lower i := by
  obtain ⟨c, _, _, _, hneg⟩ := cut_threshold hs (fun h ↦ Witness.not_tests hs h ht)
  have hc : c < 1 := (hneg 1).mp (by rwa [cut_one])
  obtain ⟨t, hct, ht₁⟩ := exists_between hc
  let S := Finset.univ.erase (Fin.last n)
  have hn' : S.Nonempty := Finset.card_pos.mp (by rw [erase_size]; omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S (fun j ↦ K.upper j / K.lower j) hn'
  have hne := (Finset.mem_erase.mp hi).1
  have hlt : K.lower i < K.upper i :=
    (le_mul_of_one_le_left (K.positive i).le h.one).trans_lt (h.below i hne)
  have h₁ : (K.cut t).upper i < K.upper i := by
    have hw := mul_lt_mul_of_pos_right (show t.val < 1 from ht₁) (sub_pos.mpr hlt)
    simp only [cut]
    linarith
  have h₂ := (lt_div_iff₀ (K.positive i)).mpr (h.below i hne)
  have h₃ := (div_lt_div_iff_of_pos_right (K.positive i)).mpr h₁
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt h₂ h₃)
  obtain ⟨hra, hrb⟩ := max_lt_iff.mp hr
  refine ⟨i, r, hne, hra, ⟨h.one.trans hra.le, ?_⟩, t, (hneg t).mpr hct,
    (div_lt_iff₀ (K.positive i)).mp hrb⟩
  intro j hj
  exact (lt_div_iff₀ (K.positive j)).mp (hr'.trans_le
    (hmin j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)))

/-- Replace one active index by the leading one without changing any
normalized marginal interval. Only the first input fails. -/
theorem trade (hn : 1 ≤ n) (hs : K.Stable) (ht : K.NegativeTests)
    (he : K.upper (Fin.last n) = K.lower (Fin.last n))
    (h : K.Admissible R) (hg : (K.tighten R h).Solved) :
    ∃ (A B : RawBox n) (i : Fin (n + 1)), i ≠ Fin.last n ∧ A.Ambiguous B ∧
      A.NegativeTests ∧ A.active = Finset.univ.erase (Fin.last n) ∧
      B.active = Finset.univ.erase i := by
  obtain ⟨i, r, hi, hr, ha, t, hc, hu⟩ := select_index hn hs ht h
  have hr₁ := h.one.trans_lt hr
  let x := r * K.lower i
  have hx : K.lower i < x := lt_mul_of_one_lt_left (K.positive i) hr₁
  let A := K.pinch i x hx.le
  let M := K.tighten r ha
  have hm : M.lower i = x := by simp [M, tighten, hi, x]
  let B := M.pinch i x hm.le
  have hA {a} (h' : A.Contains a) : K.Contains a := pinch_mem (ha.below i hi).le h'
  have hB {a} (h' : B.Contains a) : M.Contains a :=
    pinch_mem (hm.symm.le.trans (M.ordered i)) h'
  have hsA : A.Stable := fun _ h' ↦ hs _ (hA h')
  have hsB : B.Stable := fun _ h' ↦ stable_tighten hs ha _ (hB h')
  have htA : A.NegativeTests := by
    intro b hb hd
    obtain ⟨a, hmem, hw⟩ := hc b hb hd
    refine ⟨a, ⟨hmem.1, fun j ↦ ⟨(hmem.2 j).1, (hmem.2 j).2.trans ?_⟩⟩, hw⟩
    by_cases hj : j = i
    · subst j
      simpa only [A, pinch, if_pos rfl] using! hu.le
    · simp only [A, pinch, if_neg hj, cut]
      have hu' := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr (K.ordered j))
      linarith
  have hgB : B.Solved := by
    have hm' : M.Solved := by
      apply solved_of_spread ((envelope_tighten h).trans (envelope_tighten ha).symm) _ hg
      rw [spread_tighten, spread_tighten]
      exact mul_le_mul_of_nonneg_right hr.le K.spread_pos.le
    obtain ⟨b, hd, hb⟩ := hm'
    exact ⟨b, hd, fun _ h' ↦ hb _ (hB h')⟩
  have henv : A.envelope = B.envelope := by
    have hl (j : Fin n) : r * K.lower j.castSucc / (r * K.upper (Fin.last n)) =
        K.lower j.castSucc / K.upper (Fin.last n) := mul_div_mul_left _ _ ha.pos.ne'
    simp [A, B, M, envelope, pinch, tighten, hi.symm, Fin.castSucc_ne_last, hl]
  refine ⟨A, B, i, hi, ⟨hsA, hsB, henv, fun h' ↦ Witness.not_tests hsA h' htA, hgB⟩,
    htA, active_erase _ ?_ ?_, active_erase i ?_ ?_⟩
  · simpa only [A, pinch, if_neg hi.symm] using he
  · intro j hj
    by_cases hj' : j = i
    · simpa [A, pinch, hj'] using hx
    · simp only [A, pinch, if_neg hj']
      exact (lt_mul_of_one_lt_left (K.positive j) hr₁).trans (ha.below j hj)
  · simp [B, pinch, hm]
  · intro j hj
    simpa only [B, pinch, if_neg hj] using tighten_full ha hr₁ j

end

end SPR.General.WideBoxes.RawBox
