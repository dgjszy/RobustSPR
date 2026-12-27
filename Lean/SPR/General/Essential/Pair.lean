import SPR.General.Essential.Opposite

/-!
# Two fixed strict vectors outside opposite small vertex neighborhoods

The tests are on unions of regions, not restricted to independent
subboxes. The compact source set avoids the unique physical denominator
at one essential interior frequency. Strict separation now applies.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular Cover Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]} {A : Set (RowSpace n)}
  {S : Finset (Fin (n + 1))} {δ : ℝ}

/-- A compact set missing the specified actual contact denominator
can be treated with a single strict vector. -/
theorem without (H : EssentialContacts K b) (Z : Node K b) (hz : Z.x ∈ Ioo 0 1)
    (hc : IsCompact A) (hs : A ⊆ Icc K.lower K.upper) (he : vec n Z.den ∉ A) :
    ∃ v : RowSpace n, 0 < v (Fin.last n) ∧
      ∀ q ∈ A, ∀ x ∈ Icc (0 : ℝ) 1, 0 < rowDot (compactRow (numeratorPoly q) x) v := by
  have hn : (0 : RowSpace n) ∉ convexHull ℝ (rows A) := by
    intro h
    obtain ⟨D, _, _, hd⟩ := from_hull H.1 hs h
    obtain ⟨_, _, _, hh⟩ := H.2
    have hm : Z.x ∈ (D.support : Set ℝ) := by
      rw [hh]
      exact ⟨Z, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact he ((Z.same_den _ H.1 hz hi.symm).symm ▸ hd i)
  rcases A.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨1, one_pos, fun _ h ↦ (notMem_empty _ h).elim⟩
  obtain ⟨v, hv⟩ := separate hc hn
  have ht := hv q hq 1 ⟨zero_le_one, le_rfl⟩
  rw [rowDot_compactRow_one (natDegree_numeratorPoly_le _)] at ht
  have ha := K.contains_polynomial q (fun i ↦ ⟨(hs hq).1 i, (hs hq).2 i⟩)
  exact ⟨v, pos_of_mul_pos_left ht (K.coeff_pos ha (Fin.last n)).le, hv⟩

/-- Complement in the cube of one relative open corner neighborhood. -/
def outside (S : Finset (Fin (n + 1))) (δ : ℝ) (a s : Bool) : Set (RowSpace n) :=
  region S δ (0, s) ∪ region S δ (1, partner a s)

theorem compact_outside (S : Finset (Fin (n + 1))) (δ : ℝ) (a s : Bool) :
    IsCompact (outside S δ a s) :=
  (compact_region _ _ _).union (compact_region _ _ _)

theorem select (S : Finset (Fin (n + 1))) (δ : ℝ) (a : Bool) (g : Label) :
    ∃ s, region S δ g ⊆ outside S δ a s := by
  rcases g with ⟨p, t⟩
  fin_cases p
  · exact ⟨t, subset_union_left⟩
  · obtain ⟨s, hs⟩ : ∃ s, partner a s = t := by
      cases a <;> cases t <;> decide
    subst t
    exact ⟨s, subset_union_right⟩

private theorem away {g : Label} {Z : Node K b} {z : RowSpace n} (hz : z ∈ region S δ g)
    (hd : 0 < δ) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (he : mix K z = vec n Z.den) : Z.Away g := by
  obtain ⟨i, hi, hp, h⟩ := mem_region hz
  have hw := sub_pos.mpr ((ht i).mpr hi)
  refine ⟨i, hp, ?_⟩
  have hv : Z.den.coeff i = K.lower i + z i * (K.upper i - K.lower i) :=
    congrFun he.symm i
  rw [hv]
  split at h <;> rename_i h₀
  · rw [if_pos h₀]
    linarith [mul_lt_mul_of_pos_right (show z i < 1 by linarith) hw]
  · rw [if_neg h₀]
    exact lt_add_of_pos_right _ (mul_pos (hd.trans_le h) hw)

/-- Two numerator vectors, one per chosen corner. -/
abbrev Pair (n : ℕ) := Bool → RowSpace n

/-- Evaluate the normalized cube coordinates before forming the polynomial. -/
def blend (l u z : RowSpace n) : RowSpace n := fun i ↦ l i + z i * (u i - l i)

/-- Both vectors work uniformly on their assigned regions. -/
def Patches (l u : RowSpace n) (S : Finset (Fin (n + 1))) (δ : ℝ) (a : Bool) (v : Pair n) :
    Prop := ∀ s, 0 < v s (Fin.last n) ∧ ∀ z ∈ outside S δ a s, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < rowDot (compactRow (numeratorPoly (blend l u z)) x) (v s)

theorem patches (H : EssentialContacts K b) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hd : 0 < δ) : ∃ a v, Patches K.lower K.upper S δ a v := by
  obtain ⟨a, h⟩ := opposite H.1
  have hc (s) : IsCompact (mix K '' outside S δ a s) := by
    apply (compact_outside _ _ _ _).image
    apply continuous_pi
    intro i
    simp only [mix]
    fun_prop
  have hs (s) : mix K '' outside S δ a s ⊆ Icc K.lower K.upper := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Icc (0 : RowSpace n) 1 := hz.elim (fun h ↦ h.1) (fun h ↦ h.1)
    exact ⟨fun i ↦ (mix_mem K hz' i).1, fun i ↦ (mix_mem K hz' i).2⟩
  have aux (s) : ∃ v : RowSpace n, 0 < v (Fin.last n) ∧
      ∀ q ∈ mix K '' outside S δ a s, ∀ x ∈ Icc (0 : ℝ) 1,
        0 < rowDot (compactRow (numeratorPoly q) x) v := by
    obtain ⟨Z, hz, h₀, h₁⟩ := h s
    apply without H Z hz (hc s) (hs s)
    rintro ⟨z, h | h, he⟩
    · exact h₀ (away h hd ht he)
    · exact h₁ (away h hd ht he)
  choose v hv using aux
  exact ⟨a, v, fun s ↦ ⟨(hv s).1, fun z hz ↦ (hv s).2 _ ⟨z, hz, rfl⟩⟩⟩

end

end SPR.General.Essential
