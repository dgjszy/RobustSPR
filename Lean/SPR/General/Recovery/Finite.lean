import SPR.General.Recovery.Compare
import SPR.General.Recovery.Endpoints

/-!
# Exact reconstruction from n plus one rational squared frequencies
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n}

/-- A single list chosen using only K. The comparison box may even
fail stability. Zero widths are allowed on either side. -/
theorem sample (hn : 2 ≤ n) (hs : K.Stable) :
    ∃ t : Fin (n + 1) → ℚ, (∀ i, 0 < t i) ∧
      ∀ J : RawBox n, (∀ i, Same K J (t i)) ↔ Scaled K J := by
  have hp : 1 ≤ n := by omega
  obtain ⟨x,hx,hf⟩ := initial K hp
  obtain ⟨r,hr,hg⟩ := middle hn hs
  refine ⟨Fin.snoc x r,?_,fun J ↦ ⟨fun h ↦ ?_,fun h i u v ↦ ?_⟩⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hr
    | cast j => simpa using (hf j).1
  · have ha (i : Fin n) : Same K J (x i) := by simpa using h i.castSucc
    have hb : Same K J r := by simpa using h (Fin.last n)
    have hc (i : Fin n) : 0 < (x i : ℝ) ∧ Region K (x i) 1 :=
      ⟨by exact_mod_cast (hf i).1,(hf i).2⟩
    obtain ⟨c,hc',he⟩ := facing hp hs hx hc ha (Or.inl (rfl : (1 : ℝ) = 1))
    obtain ⟨d,_,ho⟩ := facing hp hs hx hc ha (Or.inr (rfl : (-1 : ℝ) = -1))
    rw [neg_neg] at ho
    have eq := align hp (by exact_mod_cast hr) hg hb he ho
    subst d
    exact endpoints hc' he ho
  rw [projective_accept,projective_accept]
  simp only [h.projective]

/-- Equality of exact normalized images determines all interval endpoints
up to one common positive factor. -/
theorem exact_image (hn : 2 ≤ n) (hs : K.Stable) :
    (∀ p, K.Projective p ↔ J.Projective p) ↔ Scaled K J := by
  refine ⟨fun h ↦ ?_,Scaled.projective⟩
  obtain ⟨t,_,ht⟩ := sample hn hs
  apply (ht J).mp
  intro i x y
  rw [projective_accept,projective_accept]
  simp only [h]

theorem all_tests (hn : 2 ≤ n) (hs : K.Stable) :
    (∀ t : ℝ, 0 < t → Same K J t) ↔ Scaled K J := by
  refine ⟨fun h ↦ ?_,fun h t _ x y ↦ ?_⟩
  · obtain ⟨t,hp,ht⟩ := sample hn hs
    exact (ht J).mp (fun i ↦ h _ (by exact_mod_cast hp i))
  rw [projective_accept, projective_accept]
  simp only [h.projective]

end
end SPR.General.Recovery
