import SPR.General.Essential.Nearest
import SPR.General.Essential.Square
import SPR.General.Lift.Exterior

/-!
# Translating a critical box without changing its widths

Adding t times the lower vertex to every member is multiplication by
1+t after contracting the box by 1/(1+t). All such translates succeed.
A nearest failed translate still has exactly the same interval widths.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Set Filter
open scoped Topology

noncomputable section

variable {n : ℕ} {K : RawBox n}

/-- Feasible translated compact rows. No stability hypothesis is needed
to formulate these inequalities on the whole translation space. -/
def Good (K : RawBox n) (u : RowSpace n) : Prop :=
  ∃ v : RowSpace n, ∀ q ∈ Icc K.lower K.upper, ∀ x ∈ Icc (0 : ℝ) 1,
    0 < rowDot (compactRow (numeratorPoly (q + u)) x) v

/-- One open half space of directions points into strict feasibility. -/
def Inward (K : RawBox n) (N : RowSpace n →ₗ[ℝ] ℝ) : Prop :=
  (∃ d, N d < 0) ∧ ∀ d, N d < 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, Good K (t • d)

theorem positive_rows (hs : K.Stable) (h : K.Solved) :
    ∃ v : RowSpace n, ∀ a, K.Contains a → ∀ x ∈ Icc (0 : ℝ) 1,
      0 < rowDot (compactRow a x) v := by
  obtain ⟨b, hd, hb⟩ := h
  have ha := K.corner_contains 0
  have hc := RawBox.zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by rintro rfl; simp at hc
  have hn := Witness.weak_coefficients hs hd.le
    (fun a h w ↦ ((Segment.frequencySPR_iff_pairing_pos (hs a h)).mp (hb a h) w).le) n
  have ht : 0 < b.coeff n := hn.lt_of_ne (by
    rw [← hd, coeff_natDegree]
    exact (leadingCoeff_ne_zero.mpr hne).symm)
  refine ⟨vec n b, fun a hm x hx ↦ ?_⟩
  rcases hx.2.eq_or_lt with rfl | hu
  · rw [rowDot_compactRow_one hm.1.le]
    exact mul_pos ht (K.coeff_pos hm (Fin.last n))
  obtain ⟨w, rfl⟩ := finite_compactification_surj hx.1 hu
  rw [rowDot_at_frequency hm.1.le, from_vec hd.le]
  exact div_pos ((Segment.frequencySPR_iff_pairing_pos (hs _ hm)).mp (hb _ hm) w)
    (by positivity)

private theorem open_good (K : RawBox n) : IsOpen {u | Good K u} := by
  unfold Good
  rw [setOf_exists]
  apply isOpen_iUnion
  intro v
  let B := Icc K.lower K.upper ×ˢ Icc (0 : ℝ) 1
  let R (z : RowSpace n × (RowSpace n × ℝ)) := (z.2.1 + z.1, z.2.2)
  have hc : Continuous R := by unfold R; fun_prop
  have h := isOpen_universal_compact (isCompact_Icc.prod isCompact_Icc : IsCompact B)
    (p := fun z : RowSpace n × (RowSpace n × ℝ) ↦
      0 < rowDot (compactRow (numeratorPoly (R z).1) (R z).2) v)
    (isOpen_lt continuous_const ((rowFunctional v).continuous_of_finiteDimensional.comp
      ((RawBox.continuous_row n).comp hc)))
  simpa only [B, R, Prod.forall, mem_prod, and_imp, forall_and_index, Set.setOf_forall,
    iInter_comm (ι := ℝ)] using h

private theorem ray (hs : K.Stable) (hc : K.Critical) {t : ℝ} (ht : 0 < t) :
    Good K (t • K.lower) := by
  have h1 : 1 < 1 + t := by linarith
  have h2 : 0 < 1 + t := by linarith
  let a : unitInterval := ⟨(1 + t)⁻¹, inv_nonneg.mpr h2.le, (inv_lt_one_of_one_lt₀ h1).le⟩
  have ha : a < 1 := inv_lt_one_of_one_lt₀ h1
  have hp := RawBox.cut_proper hs hc.1 a 1 ha
  rw [RawBox.cut_one] at hp
  obtain ⟨v, hv⟩ := positive_rows (RawBox.cut_stable hs a) (hp.inner_solved hs hc.2)
  refine ⟨v, fun q hq x hx ↦ ?_⟩
  let r := (1 + t)⁻¹ • (q + t • K.lower)
  have hr : (K.cut a).Contains (numeratorPoly r) := by
    apply RawBox.contains_polynomial
    intro i
    simp only [r, a, RawBox.cut, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    constructor
    · rw [← div_eq_inv_mul, le_div_iff₀ h2]
      linarith [hq.1 i]
    · rw [← div_eq_inv_mul, ← div_eq_inv_mul]
      field_simp
      linarith [hq.2 i]
  have hh := hv _ hr x hx
  rw [dot_flip hx, show r = (1 + t)⁻¹ • (q + t • K.lower) from rfl, dot_smul] at hh
  rw [dot_flip hx]
  exact pos_of_mul_pos_right hh (inv_nonneg.mpr h2.le)

/-- The first failed point of a supporting ball can be chosen in any
stable neighborhood. All widths, including zeros, are unchanged. -/
theorem nearby (hs : K.Stable) (hc : K.Critical) :
    ∃ J : RawBox n, J.Stable ∧ ¬J.Solved ∧
      (∀ i, J.upper i - J.lower i = K.upper i - K.lower i) ∧
      ∃ N, Inward J N := by
  obtain ⟨L, hl, hroom⟩ := K.outer hs
  let U := {u : RowSpace n | ∀ i, L.lower i < K.lower i + u i ∧ K.upper i + u i < L.upper i}
  have hu : IsOpen U := by
    simp only [U, setOf_forall, setOf_and]
    exact isOpen_iInter_of_finite fun _ ↦ (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have h0 : 0 ∈ U := by intro i; simpa using hroom i
  have hz : ¬Good K 0 := by
    rintro ⟨v, hv⟩
    apply hc.1
    refine ⟨_, K.solution_of_rows hs v ?_⟩
    rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
    simpa only [add_zero] using hv q hq x hx
  obtain ⟨u, hD, hf, N, hd, hm⟩ := nearest (open_good K) hz K.lower
    (fun _ ht ↦ ray hs hc ht) hu h0
  let J : RawBox n := {
    lower := K.lower + u
    upper := K.upper + u
    positive i := (L.positive i).trans (hD i).1
    ordered i := add_le_add_left (K.ordered i) _ }
  have hj : J.Stable := by
    intro a ha
    exact hl _ ⟨ha.1, fun i ↦ ⟨(hD i).1.le.trans (ha.2 i).1,
      (ha.2 i).2.trans (hD i).2.le⟩⟩
  refine ⟨J, hj, ?_, fun i ↦ by simp [J], N, hd, fun d h ↦ ?_⟩
  · intro h
    obtain ⟨v, hv⟩ := positive_rows hj h
    exact hf ⟨v, fun q hq ↦ hv _ (J.contains_polynomial _ (fun i ↦
      ⟨add_le_add_left (hq.1 i) _, add_le_add_left (hq.2 i) _⟩))⟩
  · filter_upwards [hm d h] with t ht
    obtain ⟨v, hv⟩ := ht
    refine ⟨v, fun q hq x hx ↦ ?_⟩
    have he : q - u ∈ Icc K.lower K.upper := by
      exact ⟨le_sub_iff_add_le.mpr hq.1, sub_le_iff_le_add.mpr hq.2⟩
    simpa only [← add_assoc, sub_add_cancel] using hv (q - u) he x hx

end

end SPR.General.Essential
