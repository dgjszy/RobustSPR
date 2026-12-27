import SPR.General.Cover.Patch

/-!
# Rational strict exclusion with four rational witness polynomials

Vary the nested upper endpoints through the critical parameter and
approximate all four test vectors at the same time. The relative
coordinate regions are compact and do not change with the parameter.
-/

namespace SPR.General.Cover

open WideBoxes Set

variable {n : ℕ} {K : RawBox n} {S : Finset (Fin (n + 1))} {δ : ℝ}

noncomputable section

/-- One vector is chosen for each parity and sign. -/
abbrev Vectors (n : ℕ) := Label → RowSpace n

/-- Openness in the cut parameter and in all four candidate numerators. -/
theorem open_patches (K : RawBox n) (S : Finset (Fin (n + 1))) (δ : ℝ) :
    IsOpen {x : unitInterval × Vectors n | ∀ g, Pass (K.cut x.1) S δ g (x.2 g)} := by
  simp only [setOf_forall]
  apply isOpen_iInter_of_finite
  intro g
  let U := {x : unitInterval × Vectors n | 0 < x.2 g (Fin.last n)}
  have ho : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
  let B := region S δ g ×ˢ Icc (0 : ℝ) 1
  let R (x : unitInterval × Vectors n) (y : RowSpace n × ℝ) :=
    compactRow (n := n) (polynomial (mix (K.cut x.1) y.1)) y.2
  let V := {x : unitInterval × Vectors n | ∀ y ∈ B, 0 < rowDot (R x y) (x.2 g)}
  have hv : IsOpen V := by
    refine isOpen_universal_compact ((compact_region S δ g).prod isCompact_Icc)
      (p := fun z : (unitInterval × Vectors n) × (RowSpace n × ℝ) ↦
        0 < rowDot (R z.1 z.2) (z.1.2 g)) ?_
    have hmix : Continuous (fun z : (unitInterval × Vectors n) × (RowSpace n × ℝ) ↦
        (mix (K.cut z.1.1) z.2.1, z.2.2)) := by
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
      apply continuous_pi
      intro j
      simp only [mix, RawBox.cut]
      fun_prop
    have hr : Continuous (fun z : (unitInterval × Vectors n) × (RowSpace n × ℝ) ↦
        R z.1 z.2) := by
      simpa only [R, Function.comp_def, polynomial, numeratorPoly] using
        (RawBox.continuous_row n).comp hmix
    apply isOpen_lt continuous_const
    simp only [rowDot]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply j).comp hr).mul
      ((continuous_apply j).comp ((continuous_apply g).comp (continuous_snd.comp continuous_fst)))
  have he : {x : unitInterval × Vectors n | Pass (K.cut x.1) S δ g (x.2 g)} = U ∩ V := by
    ext x
    constructor
    · exact fun h ↦ ⟨h.1, fun y hy ↦ h.2 _ ⟨y, hy, rfl⟩⟩
    · rintro ⟨hu, h⟩
      refine ⟨hu, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact h y hy
  rw [he]
  exact ho.inter hv

/-- A rational parameter just above c, with all entries of every vector rational. -/
theorem step {c : unitInterval} (hc : c < 1) {v : Vectors n}
    (hv : ∀ g, Pass (K.cut c) S δ g (v g)) :
    ∃ t : unitInterval, c < t ∧ (∃ q : ℚ, t.val = q) ∧
      ∃ b : Label → Fin (n + 1) → ℚ, ∀ g, Pass (K.cut t) S δ g (fun i ↦ b g i) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (open_patches K S δ) (c, v) hv
  obtain ⟨q, hq, hu⟩ := exists_rat_btwn (lt_min (show c.val < 1 from hc)
    (lt_add_of_pos_right c.val hε))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hu
  let t : unitInterval := ⟨q, c.property.1.trans hq.le, h₁.le⟩
  choose b hb ub using fun g i ↦ exists_rat_btwn (lt_add_of_pos_right (v g i) hε)
  refine ⟨t, hq, ⟨q, rfl⟩, b, hball (a := (t, fun g i ↦ (b g i : ℝ))) ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · change dist (q : ℝ) c.val < ε
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  · refine (dist_pi_lt_iff hε).mpr fun g ↦ (dist_pi_lt_iff hε).mpr fun i ↦ ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hb g i))]
    exact sub_lt_iff_lt_add'.mpr (ub g i)

/-- A rational cut of a rational box has rational endpoints also at frozen powers. -/
theorem rational_cut (hr : ∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u)
    {t : unitInterval} {q : ℚ} (hq : t.val = q) (i : Fin (n + 1)) :
    ∃ l u : ℚ, (K.cut t).lower i = l ∧ (K.cut t).upper i = u := by
  obtain ⟨l, u, hl, hu⟩ := hr i
  exact ⟨l, l + q * (u-l), hl, by simp [RawBox.cut, hq, hl, hu]⟩

/-- Preserve the support while moving to the strict exclusion side. -/
theorem rational_patches (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hr : ∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) (hn : K.NegativeTests)
    (hd : 0 < δ) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      (∀ i, ∃ l u : ℚ, J.lower i = l ∧ J.upper i = u) ∧ J.NegativeTests ∧
      ∃ b : Label → Fin (n + 1) → ℚ, ∀ g, Pass J S δ g (fun i ↦ b g i) := by
  have hf : ¬ K.Solved := fun h ↦ Witness.not_tests hs h hn
  obtain ⟨c, h₀, hc, _, hneg⟩ := RawBox.cut_threshold hs hf
  have h₁ := (hneg 1).mp (by rwa [RawBox.cut_one])
  choose v hv using patch (RawBox.cut_stable hs c)
    (fun i ↦ (RawBox.cut_support h₀ i).trans (ht i)) hc hd
  obtain ⟨t, hct, ⟨q, hq⟩, hb⟩ := step h₁ hv
  refine ⟨K.cut t, RawBox.cut_stable hs t, ?_, rational_cut hr hq, (hneg t).mpr hct, hb⟩
  exact fun i ↦ (RawBox.cut_support (h₀.trans hct) i).trans (ht i)

end

end SPR.General.Cover
