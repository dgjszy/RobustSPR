import SPR.General.Constant.Direction
import SPR.General.Constant.Closed

/-!
# Success and a simultaneous exclusion along every prefix of a sequence
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {P : Restriction}

/-- Solvability survives every sufficiently small fixed leading extension. -/
theorem solved (hs : K.Stable) (hg : K.Solved) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ[X], b.natDegree = n + 1 ∧
      ∀ δ, ∀ hd : 0 < δ, δ < r → (K.extend δ hd).Stable ∧
        ∀ a, (K.extend δ hd).Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  obtain ⟨b,_,hp,_,hw,_⟩ := RawBox.compatible_of_solved hs zero_lt_one hg
  obtain ⟨r,hr,hu⟩ := direction hs hp hw
  exact ⟨r,hr,b,hp.degree,hu⟩

theorem step (hs : K.Stable) (hg : K.Solved) (hn : Rejects K (n + 1) P)
    {u : ℝ} (hu : 0 < u) :
    ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u ∧ (K.extend δ hd).Stable ∧
      (K.extend δ hd).Solved ∧ Rejects (K.extend δ hd) (n + 2) P := by
  obtain ⟨r,hr,b,hb,hf⟩ := solved hs hg
  obtain ⟨s,hs,hp⟩ := hn.extra.extend
  obtain ⟨δ,hd,ht⟩ := exists_between (lt_min hu (lt_min hr hs))
  obtain ⟨hu',hl⟩ := lt_min_iff.mp ht
  obtain ⟨hr',hs'⟩ := lt_min_iff.mp hl
  obtain ⟨he,hw⟩ := hf δ hd hr'
  exact ⟨δ,hd,hu',he,⟨b,hb,hw⟩,hp δ hd hs'⟩

/-- One infinite list of frozen coefficients. Each prefix is stable, solvable,
and excludes the same prescribed class up to one more than its degree. -/
theorem sequence (hs : K.Stable) (hg : K.Solved) (hn : Rejects K (n + 1) P)
    {u : ℕ → ℝ} (hu : ∀ m, 0 < u m) :
    ∃ J : ∀ m : ℕ, RawBox (n + m), J 0 = K ∧
      (∀ m, (J m).Stable ∧ (J m).Solved ∧ Rejects (J m) (n + m + 1) P) ∧
      ∀ m, ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u m ∧ J (m + 1) = (J m).extend δ hd := by
  let U (m : ℕ) := {A : RawBox (n + m) // A.Stable ∧ A.Solved ∧ Rejects A (n + m + 1) P}
  have next (m : ℕ) (A : U m) :
      ∃ B : U (m + 1), ∃ δ : ℝ, ∃ hd : 0 < δ, δ < u m ∧ B.val = A.val.extend δ hd := by
    obtain ⟨δ,hd,hb,he⟩ := step A.property.1 A.property.2.1 A.property.2.2 (hu m)
    exact ⟨⟨_,he⟩,δ,hd,hb,rfl⟩
  choose f hf using next
  let seq : ∀ m, U m := Nat.rec (motive := U) ⟨K,hs,hg,hn⟩ f
  exact ⟨fun m ↦ (seq m).val,rfl,fun m ↦ (seq m).property,fun m ↦ hf m (seq m)⟩

/-- All original powers remain at the same indices. -/
theorem positions {D : ℕ → Prop} (hd : ∀ j, n < j → ¬ D j)
    {J : ∀ m, RawBox (n + m)} (h₀ : J 0 = K)
    (hp : ∀ i, K.lower i < K.upper i ↔ D i.val)
    (he : ∀ m, ∃ δ : ℝ, ∃ hd : 0 < δ, J (m + 1) = (J m).extend δ hd) :
    ∀ m i, (J m).lower i < (J m).upper i ↔ D i.val := by
  intro m
  induction m with
  | zero => exact h₀.symm ▸ hp
  | succ m ih =>
    obtain ⟨δ,hδ,hj⟩ := he m
    rw [hj]
    intro i
    induction i using Fin.lastCases with
    | last =>
      have h : ¬ D (n + m + 1) := hd _ (by omega)
      change ((J m).extend δ hδ).lower (Fin.last (n+m+1)) <
        ((J m).extend δ hδ).upper (Fin.last (n+m+1)) ↔ D (n+m+1)
      simp [RawBox.extend,h]
    | cast i => simp [RawBox.extend,ih]

end
end SPR.General.Constant
