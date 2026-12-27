import SPR.General.TwoMembers.Parity

/-!
# Lower bounds on the number of widths for a forced degree
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Auxiliary failure of strict synthesis at relative degree one. -/
def NoProper (K : RawBox n) : Prop :=
  ¬ ∃ b : ℝ[X], b.natDegree + 1 = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- The actual problem succeeds but every nonzero numerator of lower
degree, of any signs, fails even the nonnegative inequalities. -/
def NeedsDegree (K : RawBox n) : Prop :=
  K.Solved ∧ ∀ b : ℝ[X], b ≠ 0 → b.natDegree < n →
    ∃ a, K.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0

theorem NeedsDegree.noProper (hd : NeedsDegree K) : NoProper K := by
  rintro ⟨b,hb,hf⟩
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl,K.ordered i⟩)
  have hne : b ≠ 0 := by
    have h := RawBox.zero_pos ha (hf _ ha 0)
    rintro rfl
    simp at h
  obtain ⟨a,ha,w,_,hw⟩ := hd.2 b hne (by omega)
  exact hw.not_ge (hf a ha w).le

/-- The set S can also contain some frozen positions. -/
theorem NoProper.two (hn : 1 ≤ n) (hs : K.Stable) (hf : NoProper K)
    {S : Finset (Fin (n + 1))} (hm : ∀ i, K.lower i < K.upper i → i ∈ S) :
    2 ≤ S.card := by
  have hp (j : ℕ) (hj : j = 0 ∨ j = 1) :
      ∃ i ∈ S, i.val % 2 = j := by
    by_contra! h
    have hz (i : Fin (n + 1)) (hi : i.val % 2 = j) : K.lower i = K.upper i :=
      (K.ordered i).eq_or_lt.resolve_right (fun h' ↦ h i (hm i h') hi)
    apply hf
    apply RawBox.proper_parity hn hs
    rcases hj with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨i,hi,he⟩ := hp 0 (Or.inl rfl)
  obtain ⟨j,hj,ho⟩ := hp 1 (Or.inr rfl)
  have hne : i ≠ j := by rintro rfl; omega
  have ht : ({i,j} : Finset (Fin (n + 1))) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  simpa [hne] using Finset.card_le_card ht

/-- Exact count over all choices of the support and the independent endpoints. -/
def Occurs (n k : ℕ) (P : RawBox n → Prop) : Prop :=
  ∃ S : Finset (Fin (n + 1)), S.card = k ∧ ∃ J : RawBox n,
    J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧ P J

theorem Occurs.weaken {k : ℕ} (h : Occurs n k NeedsDegree) : Occurs n k NoProper := by
  obtain ⟨S,hc,L,hs,hm,hd⟩ := h
  exact ⟨S,hc,L,hs,hm,hd.noProper⟩

end
end SPR.General.Constant
