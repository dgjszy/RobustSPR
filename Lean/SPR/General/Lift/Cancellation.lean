import SPR.General.Lift.Direction

/-!
# Cancellation of a pair of opposite real roots

A positive root of the symmetric determinant makes X p - c h divisible
by X²-r² with a positive c. On the frequency axis this turns into a
positive combination of the two available directions, including at zero.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {K : RawBox n}

private theorem opposite_roots {f : ℝ[X]} {r : ℝ} (hr : 0 < r)
    (h : f.eval r = 0) (h' : f.eval (-r) = 0) : X ^ 2 - C (r ^ 2) ∣ f := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot r from h)
  rw [hg, eval_mul, eval_sub, eval_X, eval_C] at h'
  have he := (mul_eq_zero.mp h').resolve_left (by linarith)
  obtain ⟨b, hb⟩ := dvd_iff_isRoot.mpr (show g.IsRoot (-r) from he)
  refine ⟨b, ?_⟩
  rw [hg, hb, map_neg, map_pow]
  ring

/-- Positive determinant cancellation, with exact degree at the output. -/
theorem cancel_at_root {p h : ℝ[X]} (hp : Positive n p) (hh : Positive n h)
    {r : ℝ} (hr : 0 < r) (hz : p.eval r * h.eval (-r) + p.eval (-r) * h.eval r = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℝ[X], b.natDegree = n ∧
      X * p - C c * h = (X ^ 2 - C (r ^ 2)) * b := by
  let c := r * p.eval r / h.eval r
  have hc : 0 < c := div_pos (mul_pos hr (hp.real_pos r hr)) (hh.real_pos r hr)
  have he : c * h.eval r = r * p.eval r := div_mul_cancel₀ _ (hh.real_pos r hr).ne'
  let f : ℝ[X] := X * p - C c * h
  have h1 : f.eval r = 0 := by simp [f, he]
  have h2 : f.eval (-r) = 0 := by
    simp only [f, eval_sub, eval_mul, eval_X, eval_C]
    apply mul_right_cancel₀ (hh.real_pos r hr).ne'
    linear_combination -r * hz - h.eval (-r) * he
  obtain ⟨b, hb⟩ := opposite_roots hr h1 h2
  refine ⟨c, hc, b, ?_, hb⟩
  have h₁ : (X * p).natDegree = n + 2 := by
    rw [natDegree_X_mul (leadingCoeff_ne_zero.mp hp.top.ne'), hp.degree]
  have h₂ : (C c * h).natDegree = n + 1 := by rw [natDegree_C_mul hc.ne', hh.degree]
  have hf : f.natDegree = n + 2 :=
    (natDegree_sub_eq_left_of_natDegree_lt (h₂.trans_lt (by omega))).trans h₁
  have hq : (X ^ 2 - C (r ^ 2) : ℝ[X]).natDegree = 2 := by compute_degree!
  have hbn : b ≠ 0 := by rintro rfl; simp [hb] at hf
  have hqn : (X ^ 2 - C (r ^ 2) : ℝ[X]) ≠ 0 := by
    intro hv
    rw [hv, natDegree_zero] at hq
    contradiction
  rw [hb, natDegree_mul hqn hbn, hq] at hf
  omega

private theorem score_identity {p h b : ℝ[X]} {r c : ℝ}
    (he : X * p - C c * h = (X ^ 2 - C (r ^ 2)) * b) (a : ℝ[X]) (w : ℝ) :
    (w ^ 2 + r ^ 2) * Segment.pairing a b w =
      Segment.pairing (X * a) p w + c * Segment.pairing a h w := by
  have H := congrArg (fun q ↦ Segment.pairing a q w) he
  simp only [Segment.pairing, Segment.value, eval₂_mul, eval₂_X, eval₂_C, eval₂_sub,
    Complex.coe_algebraMap, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two] at H ⊢
  linear_combination H

/-- Sufficiency of one positive root. There is no parity assumption in this step. -/
theorem solved_of_root (hs : K.Stable) {p h : ℝ[X]} (hp : Positive n p) (hh : Positive n h)
    (hpw : ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < ratioRe (X * a) p w)
    (hhw : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w)
    {r : ℝ} (hr : 0 < r) (hz : p.eval r * h.eval (-r) + p.eval (-r) * h.eval r = 0) :
    K.Solved := by
  obtain ⟨c, hc, b, hd, he⟩ := cancel_at_root hp hh hr hz
  refine ⟨b, hd, fun a ha ↦ ?_⟩
  apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
  intro w
  have hh' := (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mp (hhw a ha) w
  have hp' : 0 ≤ Segment.pairing (X * a) p w := by
    by_cases hw : w = 0
    · simp [Segment.pairing, Segment.value, hw]
    have ht := hpw a ha w hw
    change 0 < (Segment.value p (axis w) / Segment.value (X * a) (axis w)).re at ht
    unfold axis at ht
    rw [Segment.real_ratio] at ht
    exact ((div_pos_iff.mp ht).resolve_right
      (fun h ↦ h.2.not_ge (Complex.normSq_nonneg _))).1.le
  have hmul := (score_identity he a w).trans_gt
    (add_pos_of_nonneg_of_pos hp' (mul_pos hc hh'))
  exact pos_of_mul_pos_right hmul (by positivity)

end SPR.General.WideBoxes.RawBox
