import SPR.General.Witness.Critical
import SPR.General.Lift.Exception
import SPR.General.Loss.Determinant
import SPR.General.Loss.Reference

/-!
# A strict higher direction forces a full weak endpoint

If a failed box has a nonzero weak numerator one degree short,
subtract a positive multiple of its product by s² from the higher
direction. The leading coefficient disappears and every finite
pairing stays strictly positive. Reversal treats the other endpoint.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes

variable {n : ℕ} {K : RawBox n} {b h : ℝ[X]}

/-- A nonzero proper weak numerator on a given stable failed box. -/
structure Weak (K : RawBox n) (b : ℝ[X]) : Prop where
  order : 3 ≤ n
  stable : K.Stable
  failed : ¬ K.Solved
  ne : b ≠ 0
  degree : b.natDegree ≤ n
  pair : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w

/-- A common strict numerator with just one extra degree and positive
leading coefficient. Other endpoint signs are not needed here. -/
structure Higher (K : RawBox n) (h : ℝ[X]) : Prop where
  degree : h.natDegree = n + 1
  top : 0 < h.leadingCoeff
  pair : ∀ a, K.Contains a → ∀ w : ℝ, 0 < Segment.pairing a h w

theorem higher_of_ratio (hs : K.Stable) (hp : RawBox.Positive n h)
    (hr : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w) : Higher K h :=
  ⟨hp.degree, hp.top, fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos
    (hs a ha)).mp (hr a ha)⟩

namespace Weak

theorem ratio (H : Weak K b) {a} (ha : K.Contains a) (w : ℝ) : 0 ≤ ratioRe a b w := by
  change 0 ≤ (Segment.value b (axis w) / Segment.value a (axis w)).re
  rw [axis, Segment.real_ratio]
  exact div_nonneg (H.pair _ ha w) (Complex.normSq_nonneg _)

theorem source (H : Weak K b) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = n ∧ IsHurwitz p ∧ ∀ w, 0 ≤ ratioRe p b w := by
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨p, hp, r, hr, he⟩ := K.projective_of_contains ha
  refine ⟨p, hp.1, hp.2.1, K.stable_iff_projective.mp H.stable _ hp, fun w ↦ ?_⟩
  have hh := H.ratio ha w
  rw [he] at hh
  simp only [ratioRe, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (r : ℂ),
    div_mul_eq_div_div, Complex.div_ofReal_re] at hh
  simpa only [zero_mul] using! (le_div_iff₀ hr).mp hh

theorem lead (H : Weak K b) : 0 < b.leadingCoeff ∧ n ≤ b.natDegree + 1 := by
  obtain ⟨p, hm, hd, hs, hw⟩ := H.source
  exact weak_numerator_degree hm hd hs H.degree H.ne hw

private theorem adjust (a b h : ℝ[X]) (u w : ℝ) :
    Segment.pairing a (h - C u * (X * (X * b))) w =
      Segment.pairing a h w + u * w^2 * Segment.pairing a b w := by
  simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
  ring

/-- The leading endpoint cannot vanish when a strict higher direction exists. -/
theorem full (H : Weak K b) (D : Higher K h) : b.natDegree = n := by
  apply H.degree.eq_of_not_lt
  intro hlt
  have hnd := H.order
  have hn := H.lead.2
  have hb : b.natDegree = n - 1 := by omega
  let u := h.leadingCoeff / b.leadingCoeff
  have hu : 0 < u := div_pos D.top H.lead.1
  let f := h - C u * (X * (X * b))
  have hd : f.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
    simp only [f, coeff_sub, coeff_C_mul, coeff_X_mul]
    rcases (show b.natDegree ≤ j by omega).eq_or_lt with he | he
    · unfold u
      rw [show j + 1 + 1 = h.natDegree by rw [D.degree]; omega,
        ← he, coeff_natDegree, coeff_natDegree, div_mul_cancel₀ _ H.lead.1.ne', sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt he, mul_zero,
        coeff_eq_zero_of_natDegree_lt (by rw [D.degree]; omega : h.natDegree < j + 1 + 1),
        sub_zero]
  apply H.failed
  apply RawBox.solved_of_finite H.stable hd
  intro a ha
  apply (Segment.frequencySPR_iff_pairing_pos (H.stable a ha)).mpr
  intro w
  unfold f
  rw [adjust]
  exact add_pos_of_pos_of_nonneg (D.pair a ha w)
    (mul_nonneg (mul_nonneg hu.le (sq_nonneg _)) (H.pair a ha w))

theorem flip (H : Weak K b) : Weak K.flip (reflect n b) := by
  have hd : (reflect n b).natDegree ≤ n := natDegree_reflect_le.trans (max_le le_rfl H.degree)
  have hs := RawBox.stable_flip H.stable
  refine ⟨H.order, hs, mt (RawBox.solved_iff_flip H.stable).mpr H.failed, ?_, hd, ?_⟩
  · intro he
    have h' := congrArg (reflect n) he
    rw [reflect_reflect] at h'
    exact H.ne (by simpa using h')
  · intro a ha w
    have hr : ∀ x, 0 ≤ ratioRe a (reflect n b) x := by
      apply weak_ratio_all_frequencies (hs a ha)
      intro x hx
      rw [RawBox.ratio_flip ha.1.le hd hx.ne', reflect_reflect]
      exact H.ratio (by simpa only [RawBox.flip_flip] using RawBox.mem_flip ha) _
    have hz : 0 ≤ (Segment.value (reflect n b) (axis w) / Segment.value a (axis w)).re :=
      hr w
    rw [axis, Segment.real_ratio] at hz
    have hp := Complex.normSq_pos.mpr (Segment.value_ne_zero (hs a ha)
      (z := axis w) (by simp [axis]))
    simpa only [zero_mul] using (le_div_iff₀ hp).mp hz

theorem origin (H : Weak K b) (D : Higher K.flip h) : 0 < b.coeff 0 := by
  have hp := H.flip.lead.1
  rwa [leadingCoeff, H.flip.full D, coeff_reflect, revAt_le le_rfl, Nat.sub_self] at hp

/-- Positive constant term eliminates the last possible imaginary root. -/
theorem hurwitz (H : Weak K b) (h₀ : 0 < b.coeff 0) : IsHurwitz b := by
  intro z hz
  have he : Segment.value b z = 0 := by simpa [IsRoot, eval_map, Segment.value] using hz
  rcases lt_trichotomy z.re 0 with hr | hr | hr
  · exact hr
  · have haxis : z = axis z.im := by apply Complex.ext <;> simp [axis, hr]
    have hne : z.im ≠ 0 := by
      intro h
      rw [haxis, h] at he
      have hzero : b.coeff 0 = 0 := by simpa [axis, Segment.value] using he
      exact h₀.ne' hzero
    rw [haxis] at he
    have hn := H.order
    have ht := (coeff_eq_zero_of_natDegree_lt (H.degree.trans_lt (Nat.lt_succ_self _))).symm.le
    exact (RawBox.no_axis_root H.stable H.failed (by omega) H.ne
      (H.degree.trans (Nat.le_succ _)) ht H.pair hne he).elim
  · obtain ⟨p, hm, hd, hs, hw⟩ := H.source
    have hright := weak_ratio_interior hm hd hs H.degree H.ne hw hr
    simp [he] at hright

end Weak

end SPR.General.Regular
