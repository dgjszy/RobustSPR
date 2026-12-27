import SPR.General.Success.RawRows
import SPR.General.Leading

/-!
# One fixed parity suffices with an independent leading interval

The common block gives a weak direction and one actual member supplies
the correction at every contact. The argument allows arbitrary degeneracies,
including zero widths on both parities.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set RadiusBound Loss

variable {n : ℕ} {K : RawBox n}

private theorem part_pos {a : ℝ[X]} (ha : K.Contains a) (i : Fin (n + 1)) (e : Bool) :
    0 ≤ (part a e).coeff i := by
  rw [part_coeff]
  split_ifs <;> first | exact (K.coeff_pos ha i).le | exact le_rfl

/-- A fixed block supports the entire box, even when the other block contains
an independently moving leading term. -/
theorem fixed_axis (hn : 1 ≤ n) (hs : K.Stable) {c : ℝ[X]} (hc : K.Contains c)
    (e : Bool) (hfix : ∀ a, K.Contains a →
      if e then evenAxis a = evenAxis c else oddAxis a = oddAxis c) :
    ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  let v : RowSpace n := fun j ↦ (part c e).coeff j
  let d : RowSpace n := fun j ↦ c.coeff j
  have hv : numeratorPoly v = part c e :=
    numeratorPoly_eq_of_degree ((degree_part ..).trans hc.1.le)
  have hd : numeratorPoly d = c := numeratorPoly_eq_of_degree hc.1.le
  have hh (r : RowSpace n) (hr : r ∈ K.rows) :
      0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d) := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩ := hr
    change x ∈ Icc (0 : ℝ) 1 at hx
    let a := numeratorPoly q
    have ha : K.Contains a := K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    change 0 ≤ rowDot (compactRow a x) v ∧
      (rowDot (compactRow a x) v = 0 → 0 < rowDot (compactRow a x) d)
    rcases eq_or_lt_of_le hx.1 with h₀ | h₀
    · rw [← h₀, rowDot_compactRow_zero, rowDot_compactRow_zero]
      exact ⟨mul_nonneg (part_pos hc 0 e) (K.coeff_pos ha 0).le,
        fun _ ↦ mul_pos (K.coeff_pos hc 0) (K.coeff_pos ha 0)⟩
    rcases lt_or_eq_of_le hx.2 with h₁ | h₁
    · obtain ⟨w, hw, rfl⟩ := physical_point ⟨h₀, h₁⟩
      have hp := pairing_part (hs a ha) (hs c hc) (hn.trans_eq ha.1.symm)
        (hn.trans_eq hc.1.symm) e (hfix a ha) hw
      have ht : 0 < (1+w^2)^n := by positivity
      rw [rowDot_at_frequency ha.1.le, rowDot_at_frequency ha.1.le, hv, hd]
      exact ⟨div_nonneg hp.1 ht.le, fun hz ↦
        div_pos (hp.2 ((div_eq_zero_iff.mp hz).resolve_right ht.ne')) ht⟩
    · rw [h₁, rowDot_compactRow_one ha.1.le, rowDot_compactRow_one ha.1.le]
      exact ⟨mul_nonneg (part_pos hc (Fin.last n) e) (K.coeff_pos ha (Fin.last n)).le,
        fun _ ↦ mul_pos (K.coeff_pos hc (Fin.last n)) (K.coeff_pos ha (Fin.last n))⟩
  obtain ⟨ε, _, hε⟩ := K.correction v d hh
  exact ⟨_, K.solution_of_rows hs _ hε⟩

private theorem fixed_coefficients {k : ℕ}
    (hk : ¬ ∃ i : Fin (n + 1), (i : ℕ) % 2 = k ∧ K.lower i < K.upper i)
    {a : ℝ[X]} (ha : K.Contains a) (j : ℕ) (hj : j % 2 = k) :
    a.coeff j = (polynomial K.lower).coeff j := by
  by_cases h : j < n + 1
  · let i : Fin (n + 1) := ⟨j, h⟩
    have he : K.upper i ≤ K.lower i := le_of_not_gt (fun ht ↦ hk ⟨i, hj, ht⟩)
    exact (((ha.2 i).2.trans he).antisymm (ha.2 i).1).trans (polynomial_coeff _ i).symm
  · rw [coeff_eq_zero_of_natDegree_lt (ha.1.trans_lt (by omega : n < j)),
      coeff_eq_zero_of_natDegree_lt ((polynomial_degree_le K.lower).trans_lt (by omega))]

/-- A counterexample needs two distinct independent intervals of opposite parity. -/
theorem both_parities (hn : 1 ≤ n) (hs : K.Stable)
    (hf : ¬ ∃ b : ℝ[X], b.natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) :
    (∃ i : Fin (n + 1), (i : ℕ) % 2 = 0 ∧ K.lower i < K.upper i) ∧
    (∃ i : Fin (n + 1), (i : ℕ) % 2 = 1 ∧ K.lower i < K.upper i) := by
  have hc := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  constructor
  · by_contra h
    apply hf
    apply fixed_axis hn hs hc true
    intro a ha
    change evenAxis a = _
    ext j
    rw [coeff_evenAxis, coeff_evenAxis, fixed_coefficients h ha _ (by omega)]
  · by_contra h
    apply hf
    apply fixed_axis hn hs hc false
    intro a ha
    change oddAxis a = _
    ext j
    rw [coeff_oddAxis, coeff_oddAxis, fixed_coefficients h ha _ (by omega)]

end SPR.General.WideBoxes.RawBox
