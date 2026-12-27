import SPR.General.Essential.Pair

/-!
# Preserve both uniform tests on a rational strict exclusion

First move one active upper endpoint out by an arbitrarily small amount.
All nonzero weak solutions disappear. Joint openness then permits rounding
both vectors and all endpoints, keeping each frozen pair equal.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular Cover Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {S : Finset (Fin (n + 1))}
  {δ : ℝ} {a : Bool} {v : Pair n}

abbrev Data (n : ℕ) := RowSpace n × RowSpace n × Pair n

theorem open_patches (S : Finset (Fin (n + 1))) (δ : ℝ) (a : Bool) :
    IsOpen {y : Data n | Patches y.1 y.2.1 S δ a y.2.2} := by
  unfold Patches
  rw [setOf_forall]
  apply isOpen_iInter_of_finite
  intro s
  rw [setOf_and]
  apply IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
  let B := outside S δ a s ×ˢ Icc (0 : ℝ) 1
  let g (y : Data n × RowSpace n × ℝ) :=
    (blend y.1.1 y.1.2.1 y.2.1, y.2.2)
  have hg : Continuous g := by
    refine Continuous.prodMk ?_ (by fun_prop)
    apply continuous_pi
    intro i
    simp only [blend]
    fun_prop
  have h := isOpen_universal_compact
    ((compact_outside _ _ _ _).prod isCompact_Icc : IsCompact B)
    (p := fun y : Data n × RowSpace n × ℝ ↦
      0 < rowDot (compactRow (numeratorPoly (g y).1) (g y).2) (y.1.2.2 s))
    (isOpen_lt continuous_const ((continuous_rowDot n).comp
      (((RawBox.continuous_row n).comp hg).prodMk (by fun_prop))))
  simpa only [B, g, Prod.forall, mem_prod, and_imp, forall_and_index, Set.setOf_forall,
    iInter_comm (ι := ℝ)] using h

variable {U : Set (RowSpace n × RowSpace n)}

private theorem with_open (ho : IsOpen U) (S : Finset (Fin (n + 1))) (δ : ℝ) (a : Bool) :
    IsOpen {y : Data n | (y.1, y.2.1) ∈ U ∧ Patches y.1 y.2.1 S δ a y.2.2} := by
  rw [setOf_and]
  exact (ho.preimage (show Continuous (fun y : Data n ↦ (y.1, y.2.1)) by fun_prop)).inter
    (open_patches S δ a)

/-- Keep a further open condition on the original endpoints. -/
theorem enlarge_with (ho : IsOpen U) (hm : (K.lower, K.upper) ∈ U)
    (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) (hf : ¬K.Solved)
    (hv : Patches K.lower K.upper S δ a v) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      J.NegativeTests ∧ (J.lower, J.upper) ∈ U ∧ Patches J.lower J.upper S δ a v := by
  have hh : RawFailsAt S := ⟨K, hs, ht, hf⟩
  obtain ⟨i, hi, _⟩ := hh.necessary.2.2.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (with_open ho S δ a)
    (K.lower, K.upper, v) ⟨hm, hv⟩
  obtain ⟨L, hl, hL⟩ := K.outer hs
  obtain ⟨x, hx, hu⟩ := exists_between (lt_min (hL i).2 (lt_add_of_pos_right (K.upper i) hε))
  let J : RawBox n := {
    lower := K.lower
    upper j := if j = i then x else K.upper j
    positive := K.positive
    ordered j := by
      by_cases h : j = i
      · subst j
        simpa using (K.ordered i).trans hx.le
      · simpa [h] using K.ordered j }
  have hj : J.Stable := by
    intro p hp
    apply hl
    refine ⟨hp.1, fun j ↦ ⟨(hL j).1.le.trans (hp.2 j).1, (hp.2 j).2.trans ?_⟩⟩
    by_cases h : j = i
    · subst j
      simpa [J] using (lt_min_iff.mp hu).1.le
    · simpa [J, h] using (hL j).2.le
  have hp : K.Proper J := by
    refine ⟨fun j ↦ ⟨le_rfl, ?_⟩, i, Or.inr (by simpa [J] using hx)⟩
    by_cases h : j = i
    · subst j
      simpa [J] using hx.le
    · simp [J, h]
  refine ⟨J, hj, ?_, hp.negative hj hf, hball (a := (J.lower, J.upper, v)) ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      exact iff_of_true (((ht i).mpr hi).trans_le (hp.1 i).2) hi
    · simpa [J, h] using ht j
  · change dist (K.lower, J.upper, v) (K.lower, K.upper, v) < ε
    simp only [Prod.dist_eq, max_lt_iff, dist_self, hε, true_and, and_true]
    refine (dist_pi_lt_iff hε).mpr fun j ↦ ?_
    by_cases h : j = i
    · subst j
      simp only [J, if_true, Real.dist_eq, abs_of_pos (sub_pos.mpr hx)]
      exact sub_lt_iff_lt_add'.mpr (lt_min_iff.mp hu).2
    · simp [J, h, hε]

/-- Rational coordinates for both candidates. -/
abbrev RationalPair (n : ℕ) := Bool → Fin (n + 1) → ℚ

/-- Rounding also preserves a prescribed open endpoint condition. -/
theorem rational_with (ho : IsOpen U) (hm : (K.lower, K.upper) ∈ U)
    (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hn : K.NegativeTests) (hv : Patches K.lower K.upper S δ a v) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      (∀ i, ∃ l u : ℚ, J.lower i = l ∧ J.upper i = u) ∧ J.NegativeTests ∧
      (J.lower, J.upper) ∈ U ∧
      ∃ b : RationalPair n, Patches J.lower J.upper S δ a (fun s i ↦ b s i) := by
  obtain ⟨k, _, g, q, w, _, hw, hcol⟩ := Witness.strict_of_tests hn
  let f : Data n → Witness.Params n k := fun y ↦ (y.1, y.2.1, fun i ↦ w i)
  have hc : Continuous f := by unfold f; fun_prop
  have ho := (with_open ho S δ a).inter ((Witness.open_columns g q).preimage hc)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho (K.lower, K.upper, v) ⟨⟨hm, hv⟩, hcol⟩
  obtain ⟨J, hj, ha, hr, hl, hu⟩ := Witness.near_rational hs hε
  choose b hbl hbu using fun s i ↦ exists_rat_btwn (lt_add_of_pos_right (v s i) hε)
  have hnear : (J.lower, J.upper, fun s i ↦ (b s i : ℝ)) ∈
      Metric.ball (K.lower, K.upper, v) ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, hl, hu, true_and]
    refine (dist_pi_lt_iff hε).mpr fun s ↦ (dist_pi_lt_iff hε).mpr fun i ↦ ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hbl s i))]
    exact sub_lt_iff_lt_add'.mpr (hbu s i)
  have hg : Witness.Negative J.lower J.upper g q (fun i ↦ w i) := (hb hnear).2
  exact ⟨J, hj, fun i ↦ (ha i).trans (ht i), hr,
    hg.tests (fun i ↦ by exact_mod_cast (hw i).le) hj, (hb hnear).1.1, b, (hb hnear).1.2⟩

end

end SPR.General.Essential
