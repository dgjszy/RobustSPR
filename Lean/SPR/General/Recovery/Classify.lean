import SPR.General.Recovery.Frozen
import SPR.General.Recovery.Lower

/-!
# Exact locations that remove the last gain ambiguity
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Stability is already determined by these n observations. The
comparison may be taken over all endpoint arrays, including zero widths. -/
theorem anchors (hn : 2 ≤ n) (hs : K.Stable) :
    ∃ t : Fin n → ℚ, (∀ i, 0 < t i) ∧
      (∀ J : RawBox n, (∀ i, Same K J (t i)) → J.Stable) ∧
      (Anchored K ↔ ∀ J : RawBox n, (∀ i, Same K J (t i)) → Scaled K J) ∧
      (∀ J : RawBox n, (∀ i, Same K J (t i)) →
        (∃ i, K.lower i = K.upper i ∧ J.lower i = J.upper i) → Scaled K J) ∧
      (¬ Anchored K → ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i) ∧
        (∀ t : ℝ, 0 < t → Region K t 1 → Same K J t) ∧
        ¬ (∀ p, K.Projective p ↔ J.Projective p)) := by
  obtain ⟨t,ht,h⟩ := low_sample hn hs
  refine ⟨t,ht,fun J he ↦ ((h J).mp he).1,⟨?_,?_⟩,?_,?_⟩
  · intro ha J he
    obtain ⟨_,c,d,hg⟩ := (h J).mp he
    exact hg.anchored ha
  · intro hr
    by_contra ha
    obtain ⟨J,_,c,d,hg,hne⟩ := change ha
    exact hg.distinct hne (hr J ((h J).mpr ⟨hg.stable hn hs,c,d,hg⟩))
  · rintro J he ⟨i,hi,hj⟩
    obtain ⟨_,c,d,hg⟩ := (h J).mp he
    exact hg.shared hi hj
  intro ha
  obtain ⟨J,hw,c,d,hg,hne⟩ := change ha
  exact ⟨J,hg.stable hn hs,hw,fun _ ht ↦ hg.low (by omega) ht,
    mt (exact_image hn hs).mp (hg.distinct hne)⟩

/-- Two frozen positions in opposite classes are automatic for sparse
boxes. There is no restriction on the support of the comparison box. -/
theorem sparse_sample (hn : 2 ≤ n) (hs : K.Stable) (S : Finset (Fin (n + 1)))
    (hm : ∀ i, K.lower i < K.upper i → i ∈ S) (hk : S.card < (n + 1) / 2) :
    ∃ t : Fin n → ℚ, (∀ i, 0 < t i) ∧
      ∀ J : RawBox n, (∀ i, Same K J (t i)) ↔ Scaled K J := by
  obtain ⟨t,ht,_,ha,_⟩ := anchors hn hs
  refine ⟨t,ht,fun J ↦ ⟨ha.mp (sparse hm hk) J,fun h i x y ↦ ?_⟩⟩
  rw [projective_accept,projective_accept]
  simp only [h.projective]

end
end SPR.General.Recovery
