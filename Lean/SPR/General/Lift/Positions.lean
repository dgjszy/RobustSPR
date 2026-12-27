import SPR.General.Lift.Counts
import SPR.General.Lift.Margins
import SPR.General.Lift.SparseInterior

/-!
# Even orders with exact prescribed supports

If failure occurs on a specified set S at even raw order n, a monic
counterexample of order n+1 exists on S or its reflection in n.
The extra power is fixed. No other independent coefficient is opened.
-/

namespace SPR.General

open Polynomial WideBoxes

variable {n : ℕ} {S : Finset (Fin (n + 1))}

namespace WideBoxes.RawBox

variable {K : RawBox n}

/-- Only the moving coefficients of K are enlarged before taking the
weak limit. The correction by one true source keeps all signs positive. -/
theorem strict_high_inside (hn : 1 ≤ n) (hs : K.Stable) (hf : ¬ K.Solved)
    {J : RawBox n} (hi : K.Inside J) (hp : ¬ J.Blocks (n + 1)) :
    ∃ q : ℝ[X], Positive n q ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a q w := by
  unfold Blocks at hp
  push Not at hp
  obtain ⟨b, hb, hd, hnn, hw⟩ := hp
  let c := polynomial K.lower
  have hc : K.Contains c := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨δ, hδ, hpos⟩ := repair_high hd hc (fun a ha ↦ hw a (hi.mem ha))
    (fun _ ha _ hne ↦ hi.strict hs hf hn hb hd (hnn _) hw ha hne)
  let q := b + C δ * c
  have hq (a : ℝ[X]) (ha : K.Contains a) : ∀ w : ℝ, 0 < ratioRe a q w :=
    (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr (hpos a ha)
  have hdq : q.natDegree = n + 1 := by
    have hle : q.natDegree ≤ n + 1 := (natDegree_add_le ..).trans
      (max_le hd ((natDegree_C_mul_le ..).trans (hc.1.trans_le (Nat.le_succ _))))
    exact hle.eq_of_not_lt fun h ↦ hf (solved_of_finite hs (Nat.le_of_lt_succ h) hq)
  have h0 := zero_pos hc (hq c hc 0)
  have hne : q ≠ 0 := by intro he; simp [he] at h0
  have hplus (i : ℕ) : 0 ≤ q.coeff i := by
    have hci : 0 ≤ c.coeff i := by
      by_cases h : i ≤ n
      · exact (K.coeff_pos hc (⟨i, Nat.lt_succ_of_le h⟩ : Fin (n + 1))).le
      · rw [coeff_eq_zero_of_natDegree_lt (hc.1.trans_lt (lt_of_not_ge h))]
    rw [show q = b + C δ * c from rfl, coeff_add, coeff_C_mul]
    exact add_nonneg (hnn i) (mul_nonneg hδ.le hci)
  have hl : 0 < q.leadingCoeff :=
    (hplus _).lt_of_ne (leadingCoeff_ne_zero.mpr hne).symm
  exact ⟨q, ⟨hdq, hl, h0, fun _ hx ↦ positive_eval hne hplus hx⟩, hq⟩

/-- The next-order monic hypothesis excludes the high-degree obstruction
on any stable enlargement confined to the original support. -/
theorem strict_high_at (hn : 1 ≤ n) (hs : K.Stable) (hf : ¬ K.Solved)
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) (hp : ¬ FailsAt S) :
    ∃ q : ℝ[X], Positive n q ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a q w := by
  obtain ⟨J, hj, hi, hu⟩ := sparse_outer hs
  obtain ⟨b, hb, hd, hnn, hw⟩ := J.high_weak_at hj (fun i ↦ (hu i).trans (ht i)) hp
  apply strict_high_inside hn hs hf hi
  intro h
  obtain ⟨a, ha, w, he⟩ := h b hb hd hnn
  exact he.not_ge (hw _ ha w)

end WideBoxes.RawBox

/-- A failed raw box at an even order forces a monic failure one order up
in one of the two reading directions, without increasing the support. -/
theorem RawFailsAt.even_succ (h : RawFailsAt S) (hn : Even n) :
    FailsAt S ∨ FailsAt (S.map Fin.revPerm.toEmbedding) := by
  have h₁ : 1 ≤ n := le_trans (by decide) h.necessary.1
  obtain ⟨K, hs, ht, hf⟩ := h
  by_contra! hnot
  obtain ⟨q, hq, hw⟩ := RawBox.strict_high_at h₁ hs hf ht hnot.1
  have hrev (i : Fin (n + 1)) :
      K.flip.lower i < K.flip.upper i ↔ i ∈ S.map Fin.revPerm.toEmbedding := by
    change K.lower i.rev < K.upper i.rev ↔ _
    rw [ht, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨i.rev, hi, Fin.rev_rev _⟩, by
      rintro ⟨j, hj, rfl⟩
      simpa using hj⟩
  obtain ⟨p, hp, hpw⟩ := RawBox.low_of_flip (K := K)
    (RawBox.strict_high_at h₁ (RawBox.stable_flip hs)
      (fun hh ↦ hf ((RawBox.solved_iff_flip hs).mpr hh)) hrev hnot.2)
  exact hf (RawBox.solved_even_of_directions hs hn hp hq hpw hw)

/-- The same exact count is then attainable at the next monic order.
The two indices live on identical finite types. -/
theorem FailureCount.even_succ {k : ℕ} (h : FailureCount n k) (hn : Even n) :
    ∃ T : Finset (Fin (n + 1)), T.card = k ∧ FailsAt T := by
  obtain ⟨S, ht, hf⟩ := h
  rcases hf.even_succ hn with hu | hu
  · exact ⟨S, ht, hu⟩
  · exact ⟨_, by rwa [Finset.card_map], hu⟩

end SPR.General
