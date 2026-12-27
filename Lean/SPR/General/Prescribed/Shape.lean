import SPR.General.Prescribed.Dilation
import SPR.General.Prescribed.Inside
import SPR.General.Marginals.Strict

/-!
# Simultaneous rational dilation of all coefficient intervals

The two positive constants account for an overall rescaling and a
change of frequency unit. This leaves all coefficient ratios and
the exact set of moving positions unchanged, as well as strict
exclusion of all weak polynomials.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n : ℕ} {K J : RawBox n} {r : ℚ}

/-- Send a(s) to c a(d s), using the same positive rationals for all a. -/
def Rescaled (K J : RawBox n) : Prop :=
  ∃ c d : ℚ, 0 < c ∧ 0 < d ∧ ∀ i,
    J.lower i = (c : ℝ) * (K.lower i * (d : ℝ) ^ i.val) ∧
    J.upper i = (c : ℝ) * (K.upper i * (d : ℝ) ^ i.val)

theorem forward (K : RawBox n) (hr : 0 < (r : ℝ)) :
    Rescaled K (stretch K hr) := by
  have hp : 0 < r := by exact_mod_cast hr
  exact ⟨1, r⁻¹, zero_lt_one, inv_pos.mpr hp, by simp [stretch]⟩

theorem backward (K : RawBox n) (hr : 0 < (r : ℝ)) :
    Rescaled K (stretch K.flip hr).flip := by
  have hp : 0 < r := by exact_mod_cast hr
  refine ⟨(r⁻¹)^n, r, by positivity, hp, fun i ↦ ?_⟩
  have h (u : ℝ) : u * ((r : ℝ)⁻¹)^i.rev.val =
      ((r : ℝ)⁻¹)^n * (u * (r : ℝ)^i.val) := by
    have he : i.rev.val + i.val = n := by rw [Fin.val_rev]; omega
    have he' : ((r : ℝ)⁻¹)^n = ((r : ℝ)⁻¹)^i.rev.val * ((r : ℝ)⁻¹)^i.val :=
      (congrArg (fun m : ℕ ↦ ((r : ℝ)⁻¹)^m) he.symm).trans (pow_add ..)
    rw [he']
    rw [inv_pow (r : ℝ) i.val]
    have ht := pow_ne_zero i.val hr.ne'
    field_simp
  simp only [RawBox.flip, stretch, Fin.rev_rev, Rat.cast_pow, Rat.cast_inv]
  exact ⟨h _, h _⟩

theorem Rescaled.support (hr : Rescaled K J) (i) :
    J.lower i < J.upper i ↔ K.lower i < K.upper i := by
  obtain ⟨c, d, hc, hd, h⟩ := hr
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [(h i).1, (h i).2, mul_lt_mul_iff_right₀ hc', mul_lt_mul_iff_left₀ (pow_pos hd' _)]

theorem Rescaled.rational (hr : Rescaled K J)
    (hk : ∀ i, ∃ l u : ℚ, K.lower i = l ∧ K.upper i = u) (i) :
    ∃ l u : ℚ, J.lower i = l ∧ J.upper i = u := by
  obtain ⟨c, d, _, _, h⟩ := hr
  obtain ⟨l, u, hl, hu⟩ := hk i
  refine ⟨c * (l * d ^ i.val), c * (u * d ^ i.val), ?_⟩
  simp [(h i).1, (h i).2, hl, hu]

theorem Rescaled.negative (hr : Rescaled K J) (ht : K.NegativeTests) :
    J.NegativeTests := by
  obtain ⟨c, d, hc, hd, h⟩ := hr
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  intro b hb hdeg
  let f := dil (d : ℝ)⁻¹ b
  have hdn : f ≠ 0 := by
    intro he
    have he' := dil_cancel hd' b
    change dil (d : ℝ) f = b at he'
    apply hb
    rw [← he', he]
    simp [dil]
  obtain ⟨a, ha, w, hw⟩ := ht f hdn ((dil_degree (inv_pos.mpr hd') _).trans_le hdeg)
  have hm : J.Contains (C (c : ℝ) * dil d a) := by
    constructor
    · rw [natDegree_C_mul hc'.ne', dil_degree hd', ha.1]
    · intro i
      rw [coeff_C_mul, dil_coeff, (h i).1, (h i).2]
      have he := pow_pos hd' i.val
      exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (ha.2 i).1 he.le) hc'.le, mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ha.2 i).2 he.le) hc'.le⟩
  refine ⟨_, hm, (d : ℝ)⁻¹ * w, ?_⟩
  rw [RawBox.pairing_scale]
  apply mul_neg_of_pos_of_neg hc'
  have he (v : ℝ) : (v : ℂ) * axis w = axis (v * w) := by simp [axis, mul_left_comm]
  have hz : Segment.value (dil d a) (axis ((d : ℝ)⁻¹ * w)) = Segment.value a (axis w) := by
    rw [dil_value, ← he, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hd'.ne',
      Complex.ofReal_one, one_mul]
  have hf : Segment.value f (axis w) = Segment.value b (axis ((d : ℝ)⁻¹ * w)) := by
    rw [show f = dil (d : ℝ)⁻¹ b from rfl, dil_value, he]
  change (Segment.value b (axis _) * star (Segment.value (dil d a) (axis _))).re < 0
  rw [hz, ← hf]
  exact hw

end

end SPR.General.Prescribed
