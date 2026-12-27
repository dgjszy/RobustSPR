import SPR.General.Witness.Rows

/-!
# Rational endpoint lists with prescribed equalities

Strict column inequalities survive simultaneous perturbation of both
endpoint lists and the weights. On a frozen coordinate round both endpoints
to one and the same rational. Positive rational weights can be chosen even
when a real weight is zero.
-/

namespace SPR.General.Witness

open Polynomial WideBoxes Set

variable {n k : ℕ} {K : RawBox n}

private theorem near_interval {a b l u δ : ℝ}
    (ha : a < l) (hl : l ≤ u) (hb : u < b) (hd : 0 < δ) :
    ∃ x y : ℚ, a < x ∧ (x : ℝ) ≤ y ∧ (y : ℝ) < b ∧
      ((x : ℝ) < y ↔ l < u) ∧ dist (x : ℝ) l < δ ∧ dist (y : ℝ) u < δ := by
  obtain ⟨x, hx, hxl⟩ := exists_rat_btwn (max_lt ha (sub_lt_self l hd))
  obtain ⟨ha', hd'⟩ := max_lt_iff.mp hx
  have hdx : dist (x : ℝ) l < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxl)]
    linarith
  rcases hl.eq_or_lt with rfl | h
  · exact ⟨x, x, ha', le_rfl, hxl.trans hb, by simp, hdx, hdx⟩
  · obtain ⟨y, huy, hy⟩ := exists_rat_btwn (lt_min hb (lt_add_of_pos_right u hd))
    have hxy := hxl.trans (h.trans huy)
    refine ⟨x, y, ha', hxy.le, (lt_min_iff.mp hy).1, iff_of_true hxy h, hdx, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huy)]
    exact sub_lt_iff_lt_add'.mpr (lt_min_iff.mp hy).2

/-- Choose a stable rational box with precisely the same list of frozen
coordinates. An old fixed coefficient may move as a single number. -/
theorem near_rational (hs : K.Stable) {δ : ℝ} (hd : 0 < δ) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ K.lower i < K.upper i) ∧
      (∀ i, ∃ l u : ℚ, J.lower i = l ∧ J.upper i = u) ∧
      dist J.lower K.lower < δ ∧ dist J.upper K.upper < δ := by
  obtain ⟨B, hb, hr⟩ := K.outer hs
  choose l u h using fun i ↦ near_interval (hr i).1 (K.ordered i) (hr i).2 hd
  let J : RawBox n := {
    lower := fun i ↦ (l i : ℝ)
    upper := fun i ↦ (u i : ℝ)
    positive := fun i ↦ (B.positive i).trans (h i).1
    ordered := fun i ↦ (h i).2.1 }
  refine ⟨J, ?_, fun i ↦ (h i).2.2.2.1, fun i ↦ ⟨l i, u i, rfl, rfl⟩,
    (dist_pi_lt_iff hd).mpr fun i ↦ (h i).2.2.2.2.1,
    (dist_pi_lt_iff hd).mpr fun i ↦ (h i).2.2.2.2.2⟩
  intro a ha
  exact hb _ ⟨ha.1, fun i ↦ ⟨(h i).1.le.trans (ha.2 i).1,
    (ha.2 i).2.trans (h i).2.2.1.le⟩⟩

abbrev Params (n k : ℕ) := RowSpace n × RowSpace n × (Fin k → ℝ)

private theorem continuous_entry (i : Fin 4) (q : ℚ) (j : Fin (n + 1)) :
    Continuous (fun x : Params n k ↦ entry x.1 x.2.1 i q j) := by
  have hc : Continuous (fun x : Params n k ↦
      fun t : Fin (n + 1) ↦ if 0 ≤ rotatedSign i t then x.1 t else x.2.1 t) := by
    apply continuous_pi
    intro t
    by_cases h : 0 ≤ rotatedSign i t
    · simp only [if_pos h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [if_neg h]
      exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have hp := (Pole.evaluation_continuous (axis q)).comp hc
  exact Complex.continuous_re.comp (continuous_const.mul hp.star)

theorem open_columns (v : Fin k → Fin 4) (q : Fin k → ℚ) :
    IsOpen {x : Params n k | Negative x.1 x.2.1 v q x.2.2} := by
  simp only [Negative, setOf_forall]
  refine isOpen_iInter_of_finite (fun j ↦ isOpen_lt ?_ continuous_const)
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
      (continuous_entry _ _ _)

/-- Stable rational endpoints and positive rational weights suffice
without changing a single frequency or a selected corner index. -/
theorem Negative.rational {v : Fin k → Fin 4} {q : Fin k → ℚ} {w : Fin k → ℝ}
    (h : Negative K.lower K.upper v q w) (hw : ∀ i, 0 ≤ w i) (hs : K.Stable) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ K.lower i < K.upper i) ∧
      (∀ i, ∃ l u : ℚ, J.lower i = l ∧ J.upper i = u) ∧
      ∃ r : Fin k → ℚ, (∀ i, 0 < r i) ∧ Negative J.lower J.upper v q (fun i ↦ r i) := by
  obtain ⟨δ, hd, hball⟩ := Metric.isOpen_iff.mp (open_columns v q) (K.lower, K.upper, w) h
  obtain ⟨J, hj, ht, hr, hl, hu⟩ := near_rational hs hd
  choose r hrl hru using fun i ↦ exists_rat_btwn (lt_add_of_pos_right (w i) hd)
  have hpos (i) : 0 < (r i : ℝ) := (hw i).trans_lt (hrl i)
  refine ⟨J, hj, ht, hr, r, fun i ↦ by exact_mod_cast hpos i, ?_⟩
  apply hball (a := (J.lower, J.upper, fun i ↦ (r i : ℝ)))
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨hl, hu, (dist_pi_lt_iff hd).mpr ?_⟩
  intro i
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hrl i))]
  exact sub_lt_iff_lt_add'.mpr (hru i)

end SPR.General.Witness
