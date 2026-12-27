import SPR.General.Prescribed.Interval

/-!
# Exact tests for the two ends of the pole interval

A weak upper direction, combined with one strict feasible parameter,
gives every larger parameter. Conversely a compact simplex argument
bounds the feasible parameters when this weak direction is absent.
Reflection gives the lower endpoint criterion.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {g : ℝ[X]} {r d : ℝ}

/-- Positive scalar factors can be removed without changing the numerator. -/
theorem strip (hd : 0 < d) (h : FixedFactor.Solved K (C d * g)) :
    FixedFactor.Solved K g := by
  obtain ⟨f, hf, hp⟩ := h
  rw [natDegree_C_mul hd.ne'] at hf
  refine ⟨f, hf, fun a ha w ↦ ?_⟩
  have hu := hp _ ha w
  rw [mul_assoc] at hu
  simp only [ratioRe, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (d : ℂ),
    div_mul_eq_div_div, Complex.div_ofReal_re] at hu
  simpa only [ratioRe, eval₂_mul, div_mul_eq_div_div] using (div_pos_iff_of_pos_right hd).mp hu

theorem reflect_domain (hs : K.Stable) (h : r ∈ domain K) : r⁻¹ ∈ domain K.flip := by
  obtain ⟨hr, hw⟩ := h
  have ha : FixedFactor.Solved K.flip.flip (X + C r) := by rwa [RawBox.flip_flip]
  have hp := reverse (RawBox.stable_flip hs) (natDegree_X_add_C _)
    (factor_stable hr) (by simp) ha
  have he : reflect 1 (X + C r) = C r * (X + C r⁻¹) := by
    rw [reflect_add, reflect_C, reflect_one_X, pow_one, mul_add,
      ← map_mul, mul_inv_cancel₀ hr.ne', map_one, add_comm]
  rw [he] at hp
  exact ⟨inv_pos.mpr hr, strip hr hp⟩

theorem stretch_back (hd : 0 < d) (hg : FixedFactor.Solved K (dil d g)) :
    FixedFactor.Solved (stretch K hd) g := by
  have he : stretch (stretch K hd) (inv_pos.mpr hd) = K := by
    have hi (i : ℕ) (x : ℝ) : x * (d⁻¹) ^ i * (d⁻¹)⁻¹ ^ i = x := by
      rw [inv_inv, mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, mul_one]
    simp only [stretch, hi]
  have hh := transfer (inv_pos.mpr hd)
    (show FixedFactor.Solved (stretch (stretch K hd) (inv_pos.mpr hd)) (dil d g) by
      rwa [he])
  have hl : dil d⁻¹ (dil d g) = g := by
    simpa only [inv_inv] using dil_cancel (inv_pos.mpr hd) g
  rwa [hl] at hh

theorem stretch_domain (hd : 0 < d) (h : r ∈ domain K) :
    d * r ∈ domain (stretch K hd) := by
  obtain ⟨hr, f, hf, hw⟩ := h
  refine ⟨mul_pos hd hr, stretch_back hd ?_⟩
  have he : dil d (X + C (d * r)) = C d * (X + C r) := by
    simp [dil, mul_add]
  rw [he]
  refine ⟨f, by rwa [natDegree_C_mul hd.ne'], fun a ha w ↦ ?_⟩
  rw [mul_assoc]
  simp only [ratioRe, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (d : ℂ),
    div_mul_eq_div_div, Complex.div_ofReal_re]
  simpa only [ratioRe, eval₂_mul, div_mul_eq_div_div] using div_pos (hw a ha w) hd

/-- A blocked high end bounds every working r from above. -/
theorem bound (hs : K.Stable) (hb : K.Blocks (n + 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ domain K, r ≤ M := by
  let u := Essential.vec 1 (X + C (1 : ℝ))
  have hu : numeratorPoly u = X + C 1 := Essential.from_vec (natDegree_X_add_C _).le
  have hv : Valid ({u} : Set (RowSpace 1)) := by
    intro v h
    rw [Set.mem_singleton_iff] at h
    subst v
    rw [hu]
    exact ⟨factor_stable zero_lt_one, by rw [leadingCoeff_X_add_C]; exact zero_lt_one⟩
  obtain ⟨ε, he, hh⟩ := escape hs hb isCompact_singleton hv
  refine ⟨ε⁻¹, inv_pos.mpr he, fun r hr ↦ le_of_not_gt ?_⟩
  intro h
  have hd := inv_pos.mpr hr.1
  have ht : r⁻¹ < ε := by simpa using (inv_lt_inv₀ hr.1 (inv_pos.mpr he)).mpr h
  have h' := stretch_domain hd hr
  rw [inv_mul_cancel₀ hr.1.ne'] at h'
  exact hh _ hd ht _ (Set.mem_singleton u) (by rw [hu]; exact h'.2)

/-- A nonblocked high end extends every working r upward. -/
theorem larger (hs : K.Stable) (hb : ¬ K.Blocks (n + 1)) (hr : r ∈ domain K)
    {s : ℝ} (he : r ≤ s) : s ∈ domain K := by
  by_contra H
  apply hb
  intro q hn hd hp
  by_contra! hh
  obtain ⟨h, hw⟩ := hr
  obtain ⟨f, hf⟩ := linear_iff.mp hw
  have ht := h.trans_le he
  apply H
  apply (hf.test hs h).cross hs ht (hd.trans (Nat.le_succ _))
    (coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _))).le hh
  · rw [eval_mul, eval_sub, eval_C, eval_X]
    obtain ⟨hn, hp⟩ := hf.positive hs h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (RawBox.positive_eval hn hp ht).le
  · exact RawBox.positive_eval hn hp ht

end

end SPR.General.Prescribed
