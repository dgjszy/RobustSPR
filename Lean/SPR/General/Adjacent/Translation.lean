import SPR.General.Adjacent.Criterion
import SPR.General.Lift.Eventual
import SPR.General.Pole.Placement

/-!
# Translating a hypothetical counterexample on two adjacent powers

The known end pairs always succeed. An interior pair admitting one
failure admits a failure after adding any number of fixed coefficients
on either side. This also rules out failures confined to odd orders
for this family of supports.
-/

namespace SPR.General.Adjacent

open WideBoxes

variable {n m j : ℕ}

/-- The indicated consecutive indices in an index range of size d. -/
def pair (d j : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ i.val = j ∨ i.val = j + 1

@[simp] theorem mem_pair {i : Fin n} : i ∈ pair n j ↔ i.val = j ∨ i.val = j + 1 := by
  simp [pair]

private theorem frozen {K : RawBox n}
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ pair (n + 1) j)
    (i : Fin (n + 1)) (ha : i.val ≠ j) (hb : i.val ≠ j + 1) : K.lower i = K.upper i := by
  apply le_antisymm (K.ordered _)
  exact le_of_not_gt (fun h ↦ (mem_pair.mp ((ht i).mp h)).elim ha hb)

theorem interior (h : RawFailsAt (pair (n + 1) j)) : 1 ≤ j ∧ j + 1 < n := by
  have hn := h.necessary.1
  obtain ⟨K, hs, ht, hf⟩ := h
  constructor
  · by_contra! h
    exact hf (RawBox.lowest (by omega) hs fun i hi ↦ frozen ht i (by omega) (by omega))
  · by_contra! h
    exact hf (RawBox.highest (by omega) hs fun i hi ↦ frozen ht i (by omega) (by omega))

/-- The stronger Laurent obstruction is necessary for the existence
of a failed adjacent support, allowing endpoints to be changed. -/
theorem seed (h : RawFailsAt (pair (n + 1) j)) :
    ∃ K : Box n, K.Stable ∧ K.BlocksEnds ∧ Pole.Moving K {j, j + 1} := by
  obtain ⟨hl, hu⟩ := interior h
  obtain ⟨K, hs, ht, hf⟩ := h
  obtain ⟨J, hj, hw, hneg⟩ := RawBox.outer_negative (by omega) hs hf
  have ht' (i) := (hw i).trans (ht i)
  have he : J.upper (Fin.last n) = J.lower (Fin.last n) :=
    (frozen ht' _ (by simp; omega) (by simp; omega)).symm
  obtain ⟨D, hd⟩ := direction_of_pair hj hl hu (frozen ht')
  refine ⟨J.fixedScale, ?_, hd.monic_block hj hneg he, fun i ↦ ?_⟩
  · exact fun p hp ↦ J.stable_iff_projective.mp hj p ((J.projective_fixed he p).mpr hp)
  · simp only [RawBox.fixedScale, div_lt_div_iff_of_pos_right (J.positive _),
      ht', mem_pair, Fin.val_castSucc, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every allowed shift of an adjacent failure has a fixed monic leader.
The previous distances from the two ends can independently increase. -/
theorem translate (h : RawFailsAt (pair (n + 1) j)) (p : ℕ) (hm : n + p ≤ m) :
    FailsAt (pair m (p + j)) := by
  obtain ⟨_, hu⟩ := interior h
  obtain ⟨K, hs, hb, ht⟩ := seed h
  have hbd (i : ℕ) (hi : i ∈ ({j, j+1} : Set ℕ)) : i < n := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    omega
  obtain ⟨J, hj, hsupp, hf⟩ := Pole.translate hs hb hbd ht p hm
  refine ⟨J, hj, fun i ↦ ?_, hf⟩
  rw [hsupp, mem_pair]
  simp [Nat.add_assoc]

theorem count_two (h : RawFailsAt (pair (n + 1) j)) :
    (pair (n + 1) j).card = 2 := by
  have hu := (interior h).2
  let a : Fin (n + 1) := ⟨j, by omega⟩
  let b : Fin (n + 1) := ⟨j + 1, by omega⟩
  have he : pair (n + 1) j = {a, b} := by
    ext i
    simp [a, b, Fin.ext_iff]
  have hn : a ≠ b := by simp [a, b, Fin.ext_iff]
  simp [he, hn]

/-- One failure on consecutive indices anywhere would force the lowest
possible eventual threshold, with no parity exception. -/
theorem even_count (h : RawFailsAt (pair (n + 1) j)) : EvenCount 2 := by
  have ht : RawFailsAt (pair ((n + n) + 1) j) := by
    have hm := (failsAt_iff_fixed _).mp (translate h 0 (by omega : n + 0 ≤ n + n))
    have he : (pair (n + n) (0 + j)).map Fin.castSuccEmb = pair (n + n + 1) j := by
      have hu := (interior h).2
      ext i
      induction i using Fin.lastCases with
      | last => simp; omega
      | cast i => simp
    rwa [he] at hm
  exact ⟨_, ⟨n, rfl⟩, _, count_two ht, ht⟩

end SPR.General.Adjacent
