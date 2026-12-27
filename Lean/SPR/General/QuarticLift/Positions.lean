import SPR.General.QuarticLift.Transfer

/-!
# Preservation of all free positions under the three frozen extensions
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)} {S : Finset (Fin (m + 2))}

theorem support_extend {δ : ℝ} (hd : 0 < δ) {T : Finset (Fin (n + 1))}
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ T) :
    ∀ i, (K.extend _ hd).lower i < (K.extend _ hd).upper i ↔ i ∈ T.map Fin.castSuccEmb := by
  intro i
  induction i using Fin.lastCases with
  | last => simp [RawBox.extend]
  | cast j => simp [RawBox.extend, ht]

/-- The same support, read at the very same indices, gives a monic failure. -/
theorem positions (hs : J.Stable) (hl : lower J < upper J) (hd : ¬ Direction J)
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S) :
    FailsAt (S.map (Fin.castLEEmb (by omega : m + 2 ≤ m + 4))) := by
  obtain ⟨R, e, hr, he, hg, hf⟩ := realization hs hl hd
  have h₁ := support_extend (mul_pos he hr) ht
  have h₂ := support_extend he h₁
  have h₃ := support_extend (mul_pos (sq_pos_of_pos he) (scale_pos J)) h₂
  rw [Finset.map_map, Finset.map_map] at h₃
  apply (failsAt_iff_fixed _).mpr
  rw [Finset.map_map]
  exact ⟨_, hg, h₃, hf⟩

/-- Below the eventual threshold an odd box with a moving leader
must admit the weak direction, whether or not it is solvable. -/
theorem odd_direction (hs : J.Stable) (hl : lower J < upper J)
    (ht : ∀ i, J.lower i < J.upper i ↔ i ∈ S)
    (ho : Odd (m + 1)) (hn : ¬ EvenCount S.card) : Direction J := by
  by_contra hd
  have hm : MonicCount (m + 4) S.card := ⟨_, Finset.card_map _, positions hs hl hd ht⟩
  obtain ⟨p, hp⟩ := ho
  exact hn ⟨m + 4, ⟨p + 2, by omega⟩, hm.raw⟩

end
end SPR.General.QuarticLift
