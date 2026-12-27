import SPR.N8.SignedEvaluation
import SPR.N8.BandPaths

/-!
# Distinct roots paid for by comparison paths

Use induction starting at the leftmost sample. When the first two signs
differ, insert a root in the open interval. The inductive set only contains
roots strictly to its right. Repetitions of a sign add nothing.
-/

namespace SPR.N8

open Polynomial Set

noncomputable section

/-- A sign-changing polynomial has a root inside the interval. -/
theorem exists_root_between {P : ℝ[X]} {x y : ℝ} (hxy : x < y)
    (h : P.eval x * P.eval y < 0) : ∃ t ∈ Ioo x y, P.eval t = 0 := by
  rcases mul_neg_iff.mp h with h | h
  · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hxy.le
      P.continuous.continuousOn ⟨h.2.le, h.1.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro he; rw [← he] at htz; exact h.1.ne' htz),
      lt_of_le_of_ne ht.2 (by intro he; rw [he] at htz; exact h.2.ne htz)⟩, htz⟩
  · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hxy.le
      P.continuous.continuousOn ⟨h.1.le, h.2.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro he; rw [← he] at htz; exact h.1.ne htz),
      lt_of_le_of_ne ht.2 (by intro he; rw [he] at htz; exact h.2.ne' htz)⟩, htz⟩

namespace Test

variable {k : PhaseChart} {p q : ℕ} {t : Test} {P : ℝ[X]} {x : Sample → ℝ}

/-- A real interpretation for all comparisons used in the path test. -/
structure Interprets (k : PhaseChart) (p q : ℕ) (t : Test) (P : ℝ[X])
    (x : Sample → ℝ) : Prop where
  increasing : ∀ a c, Sample.valid k a = true → Sample.valid k c = true →
    Sample.before k p q a c = true → x a < x c
  signs : ∀ a, t.readable k p q a = true → Signed (t.bit k p q a) (P.eval (x a))

/-- Each change uses one distinct root, strictly above the initial point. -/
theorem Interprets.roots (H : Interprets k p q t P x)
    (a : Sample) (l : List Sample)
    (hr : (a :: l).all (t.readable k p q) = true)
    (ho : ordered k p q a l = true) :
    ∃ S : Finset ℝ, S.card = t.changes k p q a l ∧
      ∀ z ∈ S, x a < z ∧ P.eval z = 0 := by
  classical
  induction l generalizing a with
  | nil => exact ⟨∅, rfl, fun _ hz ↦ (Finset.notMem_empty _ hz).elim⟩
  | cons b l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hr
    rw [ordered, Bool.and_eq_true] at ho
    have hbr : t.readable k p q b = true := by
      have hh := hr.2
      rw [List.all_cons, Bool.and_eq_true] at hh
      exact hh.1
    have hab := H.increasing a b (Bool.and_eq_true_iff.mp hr.1).1
      (Bool.and_eq_true_iff.mp hbr).1 ho.1
    obtain ⟨S, hcard, hS⟩ := ih b hr.2 ho.2
    rw [changes]
    split_ifs with h
    · rw [zero_add]
      exact ⟨S, hcard, fun z hz ↦ ⟨hab.trans (hS z hz).1, (hS z hz).2⟩⟩
    · have hneg := (H.signs a hr.1).change (H.signs b hbr) h
      obtain ⟨z, hz, hz₀⟩ := exists_root_between hab hneg
      have hn : z ∉ S := fun hmem ↦ (hS z hmem).1.not_gt hz.2
      refine ⟨insert z S, by rw [Finset.card_insert_of_notMem hn, hcard, add_comm], ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨hz.1, hz₀⟩
      · exact ⟨hab.trans (hS y hy).1, (hS y hy).2⟩

/-- No path which has a real interpretation can exceed the degree bound. -/
theorem Interprets.no_excess (H : Interprets k p q t P x)
    (hd : P.natDegree ≤ t.budget k) (L : List Sample) : t.excess k p q L = false := by
  cases L with
  | nil => rfl
  | cons a l =>
    rw [excess]
    by_contra! hb
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hr, ho⟩, hlt⟩ := hb
    have ha := H.signs a (by rw [List.all_cons, Bool.and_eq_true] at hr; exact hr.1)
    have hn : P ≠ 0 := fun h ↦ ha.ne_zero (by rw [h, eval_zero])
    obtain ⟨S, hcard, hS⟩ := H.roots a l hr ho
    have hsub : S ⊆ P.roots.toFinset := by
      intro z hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hS z hz).2)
    have hdeg := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
    exact hlt.not_ge (hcard ▸ hdeg.trans hd)

end Test
end
end SPR.N8
