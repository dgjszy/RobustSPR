import SPR.N9.Bands.Signed
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counting changes on adjacent open intervals

A band gives one or three roots, a gap gives zero or two. An additional
root at zero is counted only when required. Shared endpoints do not
count twice, since all the marked roots are in the open intervals.
-/

namespace SPR.N9.Bands

open Polynomial Set

/-- Exhibit distinct open-interval zeros. -/
def Count (p : ℝ[X]) (a b : ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S.card = k ∧ ∀ x ∈ S, x ∈ Ioo a b ∧ p.eval x = 0

namespace Count

variable {p : ℝ[X]} {a b c x y : ℝ} {s : Bool} {n m : ℕ}

theorem zero : Count p a b 0 := ⟨∅,rfl,fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

theorem join (h : Count p a b n) (g : Count p b c m) (hab : a ≤ b) (hbc : b ≤ c) :
    Count p a c (n + m) := by
  classical
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨T,ht,hT⟩ := g
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (hS _ h₁).1.2.not_gt (hT _ h₂).1.1
  refine ⟨S ∪ T,by rw [Finset.card_union_of_disjoint hd,hs,ht],?_⟩
  intro t h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨⟨hl,hr⟩,hz⟩ := hS _ h
    exact ⟨⟨hl,hr.trans_le hbc⟩,hz⟩
  · obtain ⟨⟨hl,hr⟩,hz⟩ := hT _ h
    exact ⟨⟨hab.trans_lt hl,hr⟩,hz⟩

theorem one (h : a < b) (ha : Signed s (p.eval a)) (hb : Signed (!s) (p.eval b)) :
    Count p a b 1 := by
  have hx : ∃ z ∈ Ioo a b, p.eval z = 0 := by
    cases s
    · exact intermediate_value_Ioo h.le p.continuous.continuousOn
        (show 0 ∈ Ioo (p.eval a) (p.eval b) from ⟨ha,hb⟩)
    · exact intermediate_value_Ioo' h.le p.continuous.continuousOn
        (show 0 ∈ Ioo (p.eval b) (p.eval a) from ⟨hb,ha⟩)
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨{z},Finset.card_singleton _,fun t ht ↦ ?_⟩
  rw [Finset.mem_singleton.mp ht]
  exact ⟨hz,he⟩

theorem two (hl : a < x) (hr : x < b) (ha : Signed s (p.eval a))
    (hx : Signed (!s) (p.eval x)) (hb : Signed s (p.eval b)) : Count p a b 2 :=
  (one hl ha hx).join (one hr hx (by simpa using hb)) hl.le hr.le

theorem three (hl : a < x) (hm : x < y) (hr : y < b) (ha : Signed s (p.eval a))
    (hx : Signed (!s) (p.eval x)) (hy : Signed s (p.eval y)) (hb : Signed (!s) (p.eval b)) :
    Count p a b 3 :=
  (two hl hm ha hx hy).join (one hr hy hb) (hl.trans hm).le hr.le

/-- The intervals may touch. Their interiors must be strictly ordered. -/
theorem budget {l r : Fin n → ℝ} {cost : Fin n → ℕ} (hp : p ≠ 0)
    (hl : ∀ i, 0 ≤ l i) (ho : ∀ i j, i < j → r i ≤ l j)
    (hc : ∀ i, Count p (l i) (r i) (cost i))
    (extra : Bool) (he : extra → p.eval 0 = 0) :
    (∑ i, cost i) + extra.toNat ≤ p.natDegree := by
  classical
  choose S hS ht using hc
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S := by
    have hh {i j : Fin n} (h : i < j) : Disjoint (S i) (S j) := by
      refine Finset.disjoint_left.mpr fun x hi hj ↦ ?_
      exact (ht _ x hi).1.2.not_ge ((ho _ _ h).trans (ht _ x hj).1.1.le)
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hh h
    · exact (hh h).symm
  let U := Finset.univ.biUnion S
  have hu : U.card = ∑ i, cost i := by
    unfold U
    rw [Finset.card_biUnion hd]
    simp only [hS]
  have hU (x : ℝ) (hx : x ∈ U) : 0 < x ∧ x ∈ p.roots.toFinset := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨(hl i).trans_lt (ht i _ hi).1.1,
      Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (ht i _ hi).2)⟩
  rw [← hu]
  apply le_trans _ ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))
  cases extra
  · exact Finset.card_le_card fun _ hx ↦ (hU _ hx).2
  · have hnot : 0 ∉ U := fun h ↦ (lt_irrefl 0) (hU _ h).1
    change U.card + 1 ≤ _
    rw [← Finset.card_insert_of_notMem hnot]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (he rfl))
    exact (hU _ h).2

end Count
end SPR.N9.Bands

