import SPR.General.Witness.FixedHull
import SPR.General.Witness.Proper

/-!
# Exactly one critical box on an increasing path

The parameter space can be any preconnected linearly ordered space.
Continuous endpoints and one changed endpoint between every two
ordered parameters suffice. No common rate of growth is required.
-/

namespace SPR.General.Witness

open Polynomial WideBoxes Set

variable {n : ℕ} {T : Type*} [TopologicalSpace T] {K : T → RawBox n}

theorem strict_corners {J : RawBox n} (hs : J.Stable) (hj : J.Solved) :
    ∃ b : RowSpace n, ∀ i : Fin 4, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < rowDot (compactRow (J.corner i) x) b := by
  obtain ⟨b, hd, hb⟩ := hj
  have ha := J.corner_contains 0
  have hc := RawBox.zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by rintro rfl; simp at hc
  have hn := weak_coefficients hs hd.le
    (fun a h w ↦ ((Segment.frequencySPR_iff_pairing_pos (hs a h)).mp (hb a h) w).le) n
  have ht : 0 < b.coeff n := hn.lt_of_ne (by
    rw [← hd, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hne).symm)
  let v : RowSpace n := fun i ↦ b.coeff i
  have hv : numeratorPoly v = b := numeratorPoly_eq_of_degree hd.le
  refine ⟨v, fun i x hx ↦ ?_⟩
  have hi := J.corner_contains i
  rcases lt_or_eq_of_le hx.2 with hu | hu
  · obtain ⟨w, rfl⟩ := finite_compactification_surj hx.1 hu
    rw [rowDot_at_frequency hi.1.le, hv]
    exact div_pos ((Segment.frequencySPR_iff_pairing_pos (hs _ hi)).mp (hb _ hi) w)
      (by positivity)
  · rw [hu, rowDot_compactRow_one hi.1.le]
    exact mul_pos ht (J.coeff_pos hi (Fin.last n))

/-- Exact feasibility is open for any continuous family of stable boxes. -/
theorem open_success (hs : ∀ t, (K t).Stable)
    (hl : Continuous fun t ↦ (K t).lower) (hu : Continuous fun t ↦ (K t).upper) :
    IsOpen {t | (K t).Solved} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  obtain ⟨b, hb⟩ := strict_corners (hs t) ht
  let E (i : Fin 4) := {r | ∀ x ∈ Icc (0 : ℝ) 1,
    0 < rowDot (compactRow ((K r).corner i) x) b}
  have hopen (i : Fin 4) : IsOpen (E i) := by
    have hcorner : Continuous (fun r ↦ (K r).cornerCoeffs i) := by
      apply continuous_pi
      intro j
      by_cases h : 0 ≤ rotatedSign i j
      · simp only [RawBox.cornerCoeffs, if_pos h]
        exact (continuous_apply _).comp hl
      · simp only [RawBox.cornerCoeffs, if_neg h]
        exact (continuous_apply _).comp hu
    apply isOpen_universal_compact isCompact_Icc
      (p := fun y : T × ℝ ↦ 0 < rowDot (compactRow ((K y.1).corner i) y.2) b)
    refine isOpen_lt continuous_const ?_
    let g (y : T × ℝ) := ((K y.1).cornerCoeffs i, y.2)
    have hg : Continuous g := (hcorner.comp continuous_fst).prodMk continuous_snd
    have hR : Continuous (fun y : T × ℝ ↦
        compactRow (n := n) ((K y.1).corner i) y.2) := by
      simpa only [Function.comp_def, g, RawBox.corner, polynomial, numeratorPoly] using
        (RawBox.continuous_row n).comp hg
    exact (rowFunctional b).continuous_of_finiteDimensional.comp hR
  refine ⟨⋂ i, E i, ?_, isOpen_iInter_of_finite hopen, mem_iInter.mpr hb⟩
  intro r hr
  apply corners_suffice (hs r) b
  intro row hrow
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hrow
  exact mem_iInter.mp hr i x hx

/-- The same finitely many frequencies, corners and weights still exclude
every weak direction throughout a neighborhood. -/
theorem open_failure (hs : ∀ t, (K t).Stable)
    (hl : Continuous fun t ↦ (K t).lower) (hu : Continuous fun t ↦ (K t).upper) :
    IsOpen {t | (K t).NegativeTests} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  obtain ⟨k, hk, v, q, w, hq, hw, hn⟩ := strict_of_tests (K := K t) ht
  let f : T → Params n k := fun r ↦ ((K r).lower, (K r).upper, fun i ↦ w i)
  have hcont : Continuous f := hl.prodMk (hu.prodMk continuous_const)
  refine ⟨_, ?_, (open_columns v q).preimage hcont, hn⟩
  exact fun r hr ↦ (strict_iff (hs r)).mpr ⟨k, hk, v, q, w, hq, hw, hr⟩

theorem not_tests {J : RawBox n} (hs : J.Stable) (hj : J.Solved) : ¬ J.NegativeTests := by
  obtain ⟨b, hd, hb⟩ := hj
  intro hn
  have ha := J.corner_contains 0
  have hc := RawBox.zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨a, ha, w, h⟩ := hn b hne hd.le
  exact h.not_ge ((Segment.frequencySPR_iff_pairing_pos (hs a ha)).mp (hb _ ha) w).le

/-- Any connected family passing from success to failure encounters
a failed box with a nonzero weak numerator. -/
theorem boundary [PreconnectedSpace T] (hs : ∀ t, (K t).Stable)
    (hl : Continuous fun t ↦ (K t).lower) (hu : Continuous fun t ↦ (K t).upper)
    {s f : T} (h₀ : (K s).Solved) (h₁ : ¬ (K f).Solved) :
    ∃ t, ¬ (K t).Solved ∧ ¬ (K t).NegativeTests := by
  by_contra! h
  have hsub : (univ : Set T) ⊆ {t | (K t).Solved} ∪ {t | (K t).NegativeTests} := by
    intro r _
    exact or_iff_not_imp_left.mpr (h r)
  obtain ⟨r, _, hr, hn⟩ := isPreconnected_univ _ _ (open_success hs hl hu)
    (open_failure hs hl hu) hsub ⟨s, mem_univ _, h₀⟩ ⟨f, mem_univ _, h f h₁⟩
  exact not_tests (hs r) hr hn

/-- Along a strictly nested path the boundary occurs exactly once. -/
theorem crossing [PreconnectedSpace T] [LinearOrder T] (hs : ∀ t, (K t).Stable)
    (hl : Continuous fun t ↦ (K t).lower) (hu : Continuous fun t ↦ (K t).upper)
    (hinc : ∀ r t : T, r < t → (K r).Proper (K t))
    {s f : T} (h₀ : (K s).Solved) (h₁ : ¬ (K f).Solved) :
    ∃ c, s < c ∧ c ≤ f ∧
      (∀ t, (K t).Solved ↔ t < c) ∧ (∀ t, (K t).NegativeTests ↔ c < t) := by
  obtain ⟨c, hc, hn⟩ := boundary hs hl hu h₀ h₁
  have ht (t : T) (h : t < c) : (K t).Solved := by
    by_contra hno
    exact hn ((hinc t c h).negative (hs c) hno)
  have hw (t : T) (h : c < t) := (hinc c t h).negative (hs t) hc
  have hsuccess (t : T) : (K t).Solved ↔ t < c := by
    refine ⟨fun h ↦ ?_, ht t⟩
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · exact hlt
    · exact (hc h).elim
    · exact (not_tests (hs t) h (hw t hgt)).elim
  refine ⟨c, (hsuccess s).mp h₀, le_of_not_gt (fun h ↦ h₁ (ht f h)), hsuccess, fun t ↦ ?_⟩
  refine ⟨fun h ↦ ?_, hw t⟩
  rcases lt_trichotomy c t with hlt | rfl | hgt
  · exact hlt
  · exact (hn h).elim
  · exact (not_tests (hs t) (ht t hgt) h).elim

end SPR.General.Witness
