import SPR.General.Prescribed.Linear

/-!
# Frequency dilation with exactly the same active positions

Send each a(s) to a(s/d). All endpoints in degree j are multiplied
by the same positive scalar. Testing g on the resulting box tests
g(ds) on the original box.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n : ℕ} {K : RawBox n} {d : ℝ} {a g : ℝ[X]}

/-- Dilation of one polynomial. -/
def dil (d : ℝ) (a : ℝ[X]) := a.comp (C d * X)

theorem dil_coeff (d : ℝ) (a : ℝ[X]) (i : ℕ) :
    (dil d a).coeff i = a.coeff i * d ^ i := comp_C_mul_X_coeff

theorem dil_degree (hd : 0 < d) (a : ℝ[X]) : (dil d a).natDegree = a.natDegree := by
  rw [dil, natDegree_comp, natDegree_C_mul_X _ hd.ne', mul_one]

theorem dil_value (d : ℝ) (a : ℝ[X]) (z : ℂ) :
    Segment.value (dil d a) z = Segment.value a (d * z) := by
  simp only [Segment.value, dil, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X,
    Complex.coe_algebraMap]

theorem dil_cancel (hd : 0 < d) (a : ℝ[X]) : dil d (dil d⁻¹ a) = a := by
  ext i
  rw [dil_coeff, dil_coeff, mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, mul_one]

theorem dil_stable (hd : 0 < d) (hg : IsHurwitz g) : IsHurwitz (dil d g) := by
  intro z hz
  have he : Segment.value (dil d g) z = 0 := by simpa [IsRoot, eval_map, Segment.value] using hz
  rw [dil_value] at he
  have hn := hg _ (by simpa [IsRoot, eval_map, Segment.value] using he :
    ((g.map (algebraMap ℝ ℂ))).IsRoot (d * z))
  rw [Complex.re_ofReal_mul] at hn
  exact neg_of_mul_neg_right hn hd.le

/-- The forward change on the denominators uses the inverse scale. -/
def stretch (K : RawBox n) (hd : 0 < d) : RawBox n where
  lower i := K.lower i * (d⁻¹) ^ i.val
  upper i := K.upper i * (d⁻¹) ^ i.val
  positive i := mul_pos (K.positive i) (by positivity)
  ordered i := mul_le_mul_of_nonneg_right (K.ordered i) (by positivity)

theorem support (K : RawBox n) (hd : 0 < d) (i) :
    (stretch K hd).lower i < (stretch K hd).upper i ↔ K.lower i < K.upper i :=
  mul_lt_mul_iff_left₀ (pow_pos (inv_pos.mpr hd) i.val)

theorem mem_stretch (hd : 0 < d) (ha : K.Contains a) :
    (stretch K hd).Contains (dil d⁻¹ a) := by
  refine ⟨(dil_degree (inv_pos.mpr hd) _).trans ha.1, fun i ↦ ?_⟩
  rw [dil_coeff]
  exact ⟨mul_le_mul_of_nonneg_right (ha.2 i).1 (by positivity),
    mul_le_mul_of_nonneg_right (ha.2 i).2 (by positivity)⟩

theorem stable (hs : K.Stable) (hd : 0 < d) : (stretch K hd).Stable := by
  intro p hp
  have hm : K.Contains (dil d p) := by
    refine ⟨(dil_degree hd _).trans hp.1, fun i ↦ ?_⟩
    have h := hp.2 i
    simp only [stretch, inv_pow, ← div_eq_mul_inv] at h
    rw [dil_coeff]
    exact ⟨(div_le_iff₀ (pow_pos hd _)).mp h.1, (le_div_iff₀ (pow_pos hd _)).mp h.2⟩
  have hv := dil_stable (inv_pos.mpr hd) (hs _ hm)
  have he : dil d⁻¹ (dil d p) = p := by
    simpa only [inv_inv] using dil_cancel (inv_pos.mpr hd) p
  rwa [he] at hv

theorem transfer (hd : 0 < d) (h : FixedFactor.Solved (stretch K hd) g) :
    FixedFactor.Solved K (dil d g) := by
  obtain ⟨f, hf, hp⟩ := h
  refine ⟨dil d f, by rw [dil_degree hd, dil_degree hd, hf], fun a ha w ↦ ?_⟩
  have he : (d : ℂ) * axis w = axis (d * w) := by simp [axis, mul_left_comm]
  have hh : Segment.value (dil d⁻¹ a) (axis (d * w)) = Segment.value a (axis w) := by
    rw [← he, ← dil_value d, dil_cancel hd]
  change 0 < (Segment.value (dil d f) (axis w) /
    Segment.value (dil d g * a) (axis w)).re
  have hr := hp _ (mem_stretch hd ha) (d * w)
  change 0 < (Segment.value f (axis (d * w)) /
    Segment.value (g * dil d⁻¹ a) (axis (d * w))).re at hr
  have hmul (u v) (z) : Segment.value (u * v) z =
      Segment.value u z * Segment.value v z := eval₂_mul ..
  rw [hmul, dil_value, dil_value, he, ← hh, ← hmul]
  exact hr

end

end SPR.General.Prescribed
