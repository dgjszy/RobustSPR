import SPR.General.Cover.Geometry
import SPR.General.Witness.Critical

/-!
# A common correction on one of the four regions at a critical box

Here the source set is usually a union of subboxes. It may contain
contributions from any number of coordinates, all with the same
parity and sign. A single polynomial corrects every contact on it.
-/

namespace SPR.General.Cover

open WideBoxes Set Polynomial

variable {n : ℕ} {K : RawBox n} {S : Finset (Fin (n + 1))} {δ : ℝ}

noncomputable section

/-- All rows on one closed subset, including both compactified ends. -/
def tests (K : RawBox n) (S : Finset (Fin (n + 1))) (δ : ℝ) (g : Label) : Set (RowSpace n) :=
  (fun x : RowSpace n × ℝ ↦ compactRow (n := n) (polynomial (mix K x.1)) x.2) ''
    (region S δ g ×ˢ Icc 0 1)

theorem tests_compact (K : RawBox n) (S : Finset (Fin (n + 1))) (δ : ℝ) (g : Label) :
    IsCompact (tests K S δ g) := by
  have hc : Continuous (fun x : RowSpace n × ℝ ↦ (mix K x.1, x.2)) := by
    refine Continuous.prodMk ?_ continuous_snd
    apply continuous_pi
    intro i
    simp only [mix]
    fun_prop
  apply ((compact_region S δ g).prod isCompact_Icc).image
  simpa only [Function.comp_def, numeratorPoly, polynomial] using
    (RawBox.continuous_row n).comp hc

/-- A strict positive test vector with positive last coefficient. -/
def Pass (K : RawBox n) (S : Finset (Fin (n + 1))) (δ : ℝ) (g : Label) (v : RowSpace n) : Prop :=
  0 < v (Fin.last n) ∧ ∀ r ∈ tests K S δ g, 0 < rowDot r v

private theorem pattern {g : Label} {z : RowSpace n} (hz : z ∈ region S δ g) (hd : 0 < δ)
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) :
    ∃ i : Fin (n + 1), i.val % 2 = g.1.val ∧
      if 0 < (-1 : ℝ)^(i.val / 2) * direction g then
        (polynomial (mix K z)).coeff i < K.upper i
      else K.lower i < (polynomial (mix K z)).coeff i := by
  obtain ⟨i, hi, hp, h⟩ := mem_region hz
  have hw := sub_pos.mpr ((ht i).mpr hi)
  refine ⟨i, hp, ?_⟩
  rw [polynomial_coeff]
  simp only [mix]
  split at h <;> rename_i he
  · rw [if_pos he]
    linarith [mul_lt_mul_of_pos_right (show z i < 1 by linarith) hw]
  · rw [if_neg he]
    exact lt_add_of_pos_right _ (mul_pos (hd.trans_le h) hw)

/-- At a critical box every region admits one common full-degree
correction. The offending coordinate need not be fixed in advance. -/
theorem patch (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hc : K.Critical) (hd : 0 < δ) (g : Label) : ∃ v, Pass K S δ g v := by
  have hf : RawFailsAt S := ⟨K, hs, ht, hc.1⟩
  have hn := hf.necessary.1
  obtain ⟨b, hb, hdeg, hw⟩ := hc.weak
  have htop := (coeff_eq_zero_of_natDegree_lt (show b.natDegree < n + 1 by omega)).symm.le
  have hroot (w : ℝ) (hne : w ≠ 0) :=
    RawBox.no_axis_root hs hc.1 (by omega) hb (hdeg.trans (Nat.le_succ _)) htop hw hne
  have hnn := Witness.weak_coefficients hs hdeg hw
  let j : Fin (n + 1) := ⟨g.1.val, by omega⟩
  have hj : (j : ℕ) % 2 = g.1.val := Nat.mod_eq_of_lt g.1.isLt
  let L := K.face j (direction g)
  have hl : L.Stable := fun a ha ↦ hs a (RawBox.face_sub ha)
  obtain ⟨c, hcd, hcs⟩ := RawBox.face_solved hs (by omega) j (direction g)
  have hp := L.corner_contains 0
  have h₀ := RawBox.zero_pos hp (hcs _ hp 0)
  have hne : c ≠ 0 := by rintro rfl; simp at h₀
  have hcn := Witness.weak_coefficients hl hcd.le
    (fun a ha w ↦ ((Segment.frequencySPR_iff_pairing_pos (hl a ha)).mp (hcs a ha) w).le)
  have h₁ : 0 < c.coeff n := (hcn _).lt_of_ne (by
    rw [← hcd, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hne).symm)
  let v : RowSpace n := fun i ↦ b.coeff i
  let d : RowSpace n := fun i ↦ c.coeff i
  have hv : numeratorPoly v = b := numeratorPoly_eq_of_degree hdeg
  have hdc : numeratorPoly d = c := numeratorPoly_eq_of_degree hcd.le
  have hh (r : RowSpace n) (hr : r ∈ tests K S δ g) :
      0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d) := by
    obtain ⟨⟨z, x⟩, ⟨hz, hx⟩, rfl⟩ := hr
    change z ∈ region S δ g at hz
    change x ∈ Icc (0 : ℝ) 1 at hx
    let a := polynomial (mix K z)
    have ha : K.Contains a := K.contains_polynomial _ (mix_mem K hz.1)
    change 0 ≤ rowDot (compactRow a x) v ∧
      (rowDot (compactRow a x) v = 0 → 0 < rowDot (compactRow a x) d)
    rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
    · rw [← hx₀, rowDot_compactRow_zero, rowDot_compactRow_zero]
      exact ⟨mul_nonneg (hnn 0) (K.coeff_pos ha 0).le,
        fun _ ↦ mul_pos h₀ (K.coeff_pos ha 0)⟩
    rcases lt_or_eq_of_le hx.2 with hx₁ | hx₁
    · obtain ⟨w, hpos, rfl⟩ := Loss.physical_point ⟨hx₀, hx₁⟩
      rw [rowDot_at_frequency ha.1.le, rowDot_at_frequency ha.1.le, hv, hdc]
      have hpow : 0 < (1+w^2)^n := by positivity
      refine ⟨div_nonneg (hw _ ha w) hpow.le, fun he ↦ div_pos ?_ hpow⟩
      have hz' := (div_eq_zero_iff.mp he).resolve_right hpow.ne'
      obtain ⟨i, hi, hrel⟩ := pattern hz hd ht
      have hww := sq_pos_iff.mp hpos
      have hmem : L.Contains a := RawBox.contact_face hs (by omega) hw ha hww
        (hroot w hww) hz' (direction_ne g) (hi.trans hj.symm) hrel
      exact (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mp (hcs a hmem) w
    · rw [hx₁, rowDot_compactRow_one ha.1.le, rowDot_compactRow_one ha.1.le]
      exact ⟨mul_nonneg (hnn n) (K.coeff_pos ha (Fin.last n)).le,
        fun _ ↦ mul_pos h₁ (K.coeff_pos ha (Fin.last n))⟩
  obtain ⟨ε, hε, hpass⟩ := RawBox.correct_compact (tests_compact K S δ g) v d hh
  exact ⟨_, add_pos_of_nonneg_of_pos (hnn n) (mul_pos hε h₁), hpass⟩

end

end SPR.General.Cover
