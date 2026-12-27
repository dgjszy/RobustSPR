import SPR.General.Marginals.Strict

/-!
# Moving the common factor while keeping the normalized bounds

We use two open conditions. An initial strict obstruction survives a
sufficiently small increase in the common factor. At a first failure,
a fixed larger admissible factor still gives success a little beyond
the original critical parameter.
-/

namespace SPR.General.WideBoxes.RawBox

open Set

variable {n : ℕ} {K : RawBox n} {R : ℝ}

/-- No lower power is frozen. The leading term may be fixed. -/
def LowFull (K : RawBox n) : Prop :=
  ∀ i, i ≠ Fin.last n → K.lower i < K.upper i

theorem LowFull.factor (hk : K.LowFull) : ∃ r : ℝ, 1 < r ∧ K.Admissible r := by
  let U := {r : ℝ | ∀ i, i ≠ Fin.last n → r * K.lower i < K.upper i}
  have ho : IsOpen U := by
    simp only [U, setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.mul continuous_const) continuous_const
  have h₁ : (1 : ℝ) ∈ U := fun i hi ↦ by simpa using hk i hi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 1 h₁
  refine ⟨1 + δ / 2, by linarith, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
  linarith

theorem Admissible.down (h : K.Admissible R) {r : ℝ} (hr : r ∈ Icc 1 R) :
    K.Admissible r :=
  ⟨hr.1, fun i hi ↦
    (mul_le_mul_of_nonneg_right hr.2 (K.positive i).le).trans_lt (h.below i hi)⟩

/-- An open neighborhood of the left endpoint contains a point to its right. -/
private theorem step {a b : ℝ} (hab : a < b) {U : Set (Icc a b)}
    (ho : IsOpen U) (hl : (⟨a, le_rfl, hab.le⟩ : Icc a b) ∈ U) :
    ∃ t ∈ U, a < t.val := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho _ hl
  obtain ⟨t, ht, hb⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hδ))
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hb
  refine ⟨⟨t, ht.le, hb₁.le⟩, hball ?_, ht⟩
  change dist t a < δ
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
  linarith

/-- Continuity of both lists of endpoints when the box and the factor vary. -/
theorem continuous_tighten {X : Type*} [TopologicalSpace X] {H : X → RawBox n}
    {f : X → ℝ} (h : ∀ x, (H x).Admissible (f x)) (hf : Continuous f)
    (hl : Continuous fun x ↦ (H x).lower) (hu : Continuous fun x ↦ (H x).upper) :
    (Continuous fun x ↦ ((H x).tighten (f x) (h x)).lower) ∧
    (Continuous fun x ↦ ((H x).tighten (f x) (h x)).upper) := by
  constructor
  · apply continuous_pi
    intro i
    have hi := (continuous_apply i).comp hl
    by_cases he : i = Fin.last n
    · simpa only [tighten, if_pos he] using! hi
    · simpa only [tighten, if_neg he] using! hf.mul hi
  · apply continuous_pi
    intro i
    have hi := (continuous_apply i).comp hu
    by_cases he : i = Fin.last n
    · simpa only [tighten, if_pos he] using! hf.mul hi
    · simpa only [tighten, if_neg he] using! hi

/-- A strictly failed input still fails strictly after a small increase. -/
theorem small_change (hs : K.Stable) (ht : K.NegativeTests)
    (hr : 1 < R) (h : K.Admissible R) :
    ∃ r : ℝ, 1 < r ∧ r ≤ R ∧ ∃ h' : K.Admissible r, (K.tighten r h').NegativeTests := by
  let I := Icc (1 : ℝ) R
  let ok (r : I) := h.down r.property
  let F (r : I) := K.tighten r.val (ok r)
  obtain ⟨hl, hu⟩ := continuous_tighten (H := fun _ : I ↦ K) (f := Subtype.val)
    ok continuous_subtype_val continuous_const continuous_const
  have ho : IsOpen {r | (F r).NegativeTests} :=
    Witness.open_failure (fun r ↦ stable_tighten hs (ok r)) hl hu
  have h₁ : (F ⟨1, le_rfl, hr.le⟩).NegativeTests := by simpa [F] using ht
  obtain ⟨r, ht', hlt⟩ := step hr ho h₁
  exact ⟨_, hlt, r.property.2, ok r, ht'⟩

/-- On the cut path, fix the correlation change at the critical cut.
Success of the changed box persists beyond the first original failure. -/
theorem beyond (hn : 3 ≤ n) (hs : K.Stable) (ht : K.NegativeTests)
    (hk : K.LowFull) :
    ∃ t : unitInterval, (K.cut t).NegativeTests ∧
      ∃ r : ℝ, 1 < r ∧ ∃ h : (K.cut t).Admissible r, ((K.cut t).tighten r h).Solved := by
  have hf : ¬ K.Solved := fun h ↦ Witness.not_tests hs h ht
  obtain ⟨c, hc, hcrit, _, hneg⟩ := cut_threshold hs hf
  have hlt : c.val < 1 := (hneg 1).mp (by rwa [cut_one])
  have hfull : (K.cut c).LowFull := fun i hi ↦ (cut_support hc i).mpr (hk i hi)
  obtain ⟨r, hr, h⟩ := hfull.factor
  let I := Icc c.val 1
  let t (u : I) : unitInterval := ⟨u.val, le_trans (show 0 ≤ c.val from hc.le)
    u.property.1, u.property.2⟩
  let H (u : I) := K.cut (t u)
  have ok (u : I) : (H u).Admissible r := by
    refine ⟨h.one, fun i hi ↦ (h.below i hi).trans_le ?_⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_right u.property.1
      (sub_nonneg.mpr (K.ordered i))) _
  let F (u : I) := (H u).tighten r (ok u)
  have hu : Continuous (fun u ↦ (H u).upper) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  obtain ⟨hl', hu'⟩ := continuous_tighten (H := H) (f := fun _ ↦ r)
    ok continuous_const continuous_const hu
  have ho : IsOpen {u | (F u).Solved} :=
    Witness.open_success (fun u ↦ stable_tighten (cut_stable hs _) (ok u)) hl' hu'
  have h₀ : (F ⟨c.val, le_rfl, hlt.le⟩).Solved :=
    hcrit.tighten_solved (cut_stable hs _) hn hr h
  obtain ⟨u, hu₀, hu₁⟩ := step hlt ho h₀
  exact ⟨t u, (hneg _).mpr hu₁, r, hr, ok u, hu₀⟩

end SPR.General.WideBoxes.RawBox
