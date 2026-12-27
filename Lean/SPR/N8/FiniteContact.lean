import SPR.N8.PhysicalContactMoments

/-!
# The eight- and nine-point physical failure certificates

The support contains zero whenever possible, and otherwise contains the
infinite end whenever possible. A reference missing both coefficients
is retained in the zero case. The moment identity uses all nine columns.
-/

namespace SPR.N8

open Polynomial Set Complex SPR.General

noncomputable section

/-- Positive-frequency indices in the canonical nine-row order. The reference
coefficients determine whether to omit either physical end. -/
def finiteContactIndices (b : ℝ[X]) : Finset (Fin 9) :=
  Finset.univ.filter fun i ↦ (i ≠ 0 ∨ b.coeff 0 ≠ 0) ∧ (i ≠ 8 ∨ ¬ (b.coeff 0 ≠ 0 ∧ b.coeff 8 = 0))

private theorem finiteContactIndices_eq {K : Box 8} {b : ℝ[X]}
    (r : Fin 9 → PhysicalContactRow K b) (hr : StrictMono (fun i ↦ (r i).coordinate))
    (hz : (r 0).coordinate = 0 ↔ b.coeff 0 = 0)
    (ho : (r 8).coordinate = 1 ↔ b.coeff 0 ≠ 0 ∧ b.coeff 8 = 0) :
    Finset.univ.filter (fun i ↦ (r i).coordinate ∈ Ioo 0 1) = finiteContactIndices b := by
  classical
  have hlo (i : Fin 9) : 0 < (r i).coordinate ↔ i ≠ 0 ∨ b.coeff 0 ≠ 0 := by
    by_cases hi : i = 0
    · subst i
      simp only [ne_eq, not_true_eq_false, false_or, ← hz]
      exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (r 0).coordinate_mem.1 (Ne.symm h)⟩
    · have hi' : (0 : Fin 9) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
      exact ⟨fun _ ↦ Or.inl hi, fun _ ↦ (r 0).coordinate_mem.1.trans_lt (hr hi')⟩
  have hhi (i : Fin 9) : (r i).coordinate < 1 ↔ i ≠ 8 ∨ ¬ (b.coeff 0 ≠ 0 ∧ b.coeff 8 = 0) := by
    by_cases hi : i = 8
    · subst i
      simp only [ne_eq, not_true_eq_false, false_or, ← ho]
      exact ⟨ne_of_lt, lt_of_le_of_ne (r 8).coordinate_mem.2⟩
    · have hi' : i < (8 : Fin 9) := lt_of_le_of_ne (Fin.le_last i) hi
      exact ⟨fun _ ↦ Or.inl hi, fun _ ↦ (hr hi').trans_le (r 8).coordinate_mem.2⟩
  ext i
  simp only [finiteContactIndices, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo,
    hlo, hhi]

/-- Canonical finite contact data with the original nine-column moments. -/
structure FiniteContactWitness (K : Box 8) (b : ℝ[X]) where
  denominator : Fin 9 → ℝ[X]
  frequency : Fin 9 → ℝ
  weight : Fin 9 → ℝ
  height : Fin 9 → ℝ
  zeroMass : ℝ
  topMass : ℝ
  orientation : ℝ
  member : ∀ i, K.Contains (denominator i)
  zeroMass_nonneg : 0 ≤ zeroMass
  topMass_nonneg : 0 ≤ topMass
  zeroMass_pos : 0 < zeroMass ↔ b.coeff 0 = 0
  topMass_pos : 0 < topMass ↔ b.coeff 0 ≠ 0 ∧ b.coeff 8 = 0
  zero_orient : b.coeff 0 = 0 → orientation < 0
  top_orient : b.coeff 0 ≠ 0 ∧ b.coeff 8 = 0 → 0 < orientation
  physical : ∀ i ∈ finiteContactIndices b,
    0 < frequency i ∧ 0 < weight i ∧
    0 < orientation * ((-1 : ℝ) ^ (8 - (i : ℕ)) * height i) ∧
    Segment.value (denominator i) (axis (frequency i)) =
      axis (frequency i) * (height i : ℂ) * Segment.value b (axis (frequency i))
  ordered : ∀ i ∈ finiteContactIndices b, ∀ j ∈ finiteContactIndices b,
    i < j → (frequency i) ^ 2 < (frequency j) ^ 2
  moment : ∀ f : RowSpace 8,
    ∑ i ∈ finiteContactIndices b, weight i * Segment.pairing (denominator i)
      (numeratorPoly f) (frequency i) = -zeroMass * f 0 - topMass * f (Fin.last 8)

/-- The number of finite rows is eight at a single physical end and nine
if both physical coefficients are nonzero. -/
theorem FiniteContactWitness.card {K : Box 8} {b : ℝ[X]} (D : FiniteContactWitness K b) :
    (finiteContactIndices b).card =
      if 0 < D.zeroMass ∨ 0 < D.topMass then 8 else 9 := by
  by_cases h₀ : b.coeff 0 = 0
  · rw [if_pos (Or.inl (D.zeroMass_pos.mpr h₀))]
    rw [show finiteContactIndices b = Finset.univ.erase 0 by
      ext i; simp [finiteContactIndices, h₀]]
    decide
  by_cases h₈ : b.coeff 8 = 0
  · rw [if_pos (Or.inr (D.topMass_pos.mpr ⟨h₀, h₈⟩))]
    rw [show finiteContactIndices b = Finset.univ.erase 8 by
      ext i; simp [finiteContactIndices, h₀, h₈]]
    decide
  · rw [if_neg (fun h ↦ h.elim (fun h ↦ h₀ (D.zeroMass_pos.mp h))
      (fun h ↦ h₈ (D.topMass_pos.mp h).2))]
    simp [finiteContactIndices, h₀, h₈]

/-- The physical witness is obtained from the same reference and same box
as the first-loss certificate. -/
theorem exists_finiteContactWitness {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    Nonempty (FiniteContactWitness K (numeratorPoly D.weak)) := by
  classical
  obtain ⟨R, hz, ho⟩ := exists_canonical_contactRows hs hf D
  obtain ⟨μ, hμ, hsum⟩ := R.positive_weights
  let r := R.row
  let τ := R.orientation
  have hr := R.ordered
  have hsign := R.alternating
  obtain ⟨w, ν, l, hphys, hord, hmom⟩ := exists_uncompactified_contactMoment hs hf D r hr μ hμ hsum
  have hS := finiteContactIndices_eq r hr hz ho
  rw [hS] at hphys hord hmom
  have ha₀ : 0 < (r 0).denominator.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ (r 0).member)
      (by rw [(r 0).member.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  let m₀ := if (r 0).coordinate = 0 then μ 0 * (r 0).denominator.coeff 0 else 0
  let m₈ := if (r 8).coordinate = 1 then μ 8 else 0
  have hm₀ : 0 < m₀ ↔ (numeratorPoly D.weak).coeff 0 = 0 := by
    rw [← hz]
    change 0 < m₀ ↔ (r 0).coordinate = 0
    by_cases h : (r 0).coordinate = 0 <;> simp [m₀, h, mul_pos (hμ 0) ha₀]
  have hm₈ : 0 < m₈ ↔ (numeratorPoly D.weak).coeff 0 ≠ 0 ∧
      (numeratorPoly D.weak).coeff 8 = 0 := by
    rw [← ho]
    change 0 < m₈ ↔ (r 8).coordinate = 1
    by_cases h : (r 8).coordinate = 1 <;> simp [m₈, h, hμ 8]
  refine ⟨⟨fun i ↦ (r i).denominator, w, ν, l, m₀, m₈, τ, (fun i ↦ (r i).member),
    ?_, ?_, hm₀, hm₈, ?_, ?_, ?_, hord, ?_⟩⟩
  · dsimp only [m₀]
    split_ifs
    · exact (mul_pos (hμ 0) ha₀).le
    · exact le_rfl
  · dsimp only [m₈]
    split_ifs
    · exact (hμ 8).le
    · exact le_rfl
  · intro h
    have p := R.alternating 0
    norm_num at p
    exact neg_of_mul_pos_left p (R.atZero 0 (hz.mpr h)).le
  · intro h
    have p := R.alternating 8
    norm_num at p
    exact pos_of_mul_pos_left p (R.atOne 8 (ho.mpr h)).le
  · intro i hi
    obtain ⟨hwi, hνi, _, hfactor, _, hvalue⟩ := hphys i hi
    have hi' : i ∈ Finset.univ.filter (fun j : Fin 9 ↦ (r j).coordinate ∈ Ioo 0 1) := by
      rwa [hS]
    have hcoord := (Finset.mem_filter.mp hi').2.1
    have hp := hsign i
    rw [hfactor] at hp
    have hp' : 0 < (r i).coordinate * (τ * ((-1 : ℝ) ^ (8 - (i : ℕ)) * l i)) := by
      convert hp using 1
      ring
    exact ⟨hwi, hνi, pos_of_mul_pos_right hp' hcoord.le, hvalue⟩
  · intro f
    rw [hmom]
    dsimp only [m₀, m₈]
    split_ifs <;> ring

/-- A failure of the original eighth-order proposition supplies a stable failed
box with eight or nine positive-frequency rows and
at most one nonzero physical endpoint mass. -/
theorem firstLoss_finite_contacts (hf : ¬ RobustSPRStatement) :
    ∃ (K : Box 8) (D : K.ContactCertificate)
      (T : FiniteContactWitness K (numeratorPoly D.weak)),
      K.Stable ∧ ¬ K.HasSPR ∧
      (T.zeroMass = 0 ∨ T.topMass = 0) ∧
      (finiteContactIndices (numeratorPoly D.weak)).card =
        if 0 < T.zeroMass ∨ 0 < T.topMass then 8 else 9 := by
  obtain ⟨K, hs, hfail, ⟨D⟩⟩ := firstLoss hf
  obtain ⟨T⟩ := exists_finiteContactWitness hs hfail D
  refine ⟨K, D, T, hs, hfail, ?_, T.card⟩
  by_cases h₀ : (numeratorPoly D.weak).coeff 0 = 0
  · exact Or.inr ((le_of_not_gt fun h ↦ (T.topMass_pos.mp h).1 h₀).antisymm T.topMass_nonneg)
  · exact Or.inl ((le_of_not_gt fun h ↦ h₀ (T.zeroMass_pos.mp h)).antisymm T.zeroMass_nonneg)

end

end SPR.N8
