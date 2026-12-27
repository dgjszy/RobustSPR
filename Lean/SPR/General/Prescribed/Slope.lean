import SPR.General.Prescribed.Adaptive

/-!
# Residue orientation of the adjacent Euler polynomial

On the negative squared-frequency axis, the two Euler determinants
have opposite signs. At each positive root of the common polynomial
this determines its value at the reflected point, solely by parity
of the lower of the two moving exponents.
-/

namespace SPR.General.Prescribed

open Polynomial RadiusBound Adjacent WideBoxes

noncomputable section

variable {n : ℕ} {K : RawBox n} {a : ℝ[X]} {r : ℝ}

theorem reflected_signs (ha : a.Monic) (hd : a.natDegree = n)
    (hn : 2 ≤ n) (hs : IsHurwitz a) {x : ℝ} (hx : x < 0) :
    (axisWronskian (evenAxis a) (oddAxis a)).eval x < 0 ∧
      0 < (axisWronskianOne (evenAxis a) (oddAxis a)).eval x := by
  let F := evenAxis a
  let J := oddAxis a
  let R := axisRoots (by omega : 1 ≤ n) ha hd hs
  let u := R.even
  have he : (F.eval x) ≠ 0 := by
    simpa only [neg_neg] using
      (reflected_axes_pos ha hs (by omega) (neg_nonneg.mpr hx.le)).1.ne'
  have hu (i : Fin (n / 2)) : x ≠ u i := (hx.trans (R.even_pos i)).ne
  let Q := oddOverEven ha hd (by omega) hs R
  have h₀ : 0 < ∑ i, Q.mass i / (x - u i)^2 := by
    have hi : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun i _ ↦ div_pos (Q.mass_pos i)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hu i)))) Finset.univ_nonempty
  have h₁ : 0 < Q.constant + ∑ i, Q.mass i * u i / (x - u i)^2 := by
    have hi : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
    exact add_pos_of_nonneg_of_pos Q.constant_nonneg (Finset.sum_pos
      (fun i _ ↦ div_pos (mul_pos (Q.mass_pos i) (R.even_pos i))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (hu i)))) Finset.univ_nonempty)
  have hq : J.eval x / F.eval x = Q.constant + ∑ i, Q.mass i / (u i - x) :=
    Q.eval_ratio x hu
  have ht : (J.derivative.eval x * F.eval x - J.eval x * F.derivative.eval x) /
      (F.eval x)^2 = ∑ i, Q.mass i / (x - u i)^2 := Q.deriv_ratio x hu
  rw [← ht] at h₀
  have hi (i) : Q.mass i * u i / (x - u i)^2 =
      x * (Q.mass i / (x - u i)^2) + Q.mass i / (u i - x) := by
    field_simp [sub_ne_zero.mpr (hu i), sub_ne_zero.mpr (hu i).symm]
    ring
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum _ _ x, ← ht] at h₁
  change (axisWronskian F J).eval x < 0 ∧ 0 < (axisWronskianOne F J).eval x
  simp only [axisWronskianOne, axisWronskian, eval_sub, eval_add, eval_mul, eval_euler]
  constructor
  · have hp := (div_pos_iff_of_pos_right (sq_pos_of_ne_zero he)).mp h₀
    linarith only [mul_neg_of_neg_of_pos hx hp]
  · rw [← add_assoc, add_right_comm, ← hq] at h₁
    field_simp [he] at h₁
    linarith only [(div_pos_iff_of_pos_right (sq_pos_of_ne_zero he)).mp h₁]

private theorem axes (p : ℝ[X]) (x : ℝ) :
    p.eval x = (evenAxis p).eval (-(x^2)) + x * (oddAxis p).eval (-(x^2)) := by
  nth_rw 1 [← assemble_axes p]
  simp only [assemble, eval_add, eval_mul, expand_eval, eval_comp, eval_neg, eval_X]

theorem monic_pencil (ha : a.Monic) (hd : a.natDegree = n) (hn : 2 ≤ n)
    (hs : IsHurwitz a) (j : ℕ) (hr : 0 < r) (hz : (pencil a j).eval r = 0) :
    0 < (-1 : ℝ)^j * (pencil a j).eval (-r) := by
  have h := reflected_signs ha hd hn hs (neg_neg_of_pos (sq_pos_of_pos hr))
  have hp := RawBox.positive_eval ha.ne_zero (hurwitz_coeff_nonneg ha hs) hr
  apply pos_of_mul_pos_right _ hp.le
  rw [axes a r, axes (pencil a j) (-r), neg_sq]
  rw [axes] at hz
  simp only [pencil, Loss.even_assemble, Loss.odd_assemble, shift, eval_sub,
    eval_mul, eval_C] at hz ⊢
  simp only [axisWronskianOne, axisWronskian, eval_add, eval_sub, eval_mul] at h
  rcases Nat.even_or_odd j with h' | h'
  · obtain ⟨k, hk⟩ := h'
    have he : (j + 1) / 2 = j / 2 := by omega
    rw [he] at hz ⊢
    rw [hk, pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    rw [hk] at hz
    linear_combination 2 * r * h.1 - ((evenAxis a).eval (-(r^2)) -
      r * (oddAxis a).eval (-(r^2))) * hz
  · have he : (j + 1) / 2 = j / 2 + 1 := by obtain ⟨k, hk⟩ := h'; omega
    rw [he, Nat.cast_add, Nat.cast_one] at hz ⊢
    rw [h'.neg_one_pow]
    linear_combination 2 * r * h.2 + ((evenAxis a).eval (-(r^2)) -
      r * (oddAxis a).eval (-(r^2))) * hz

theorem pencil_sign (hs : K.Stable) (hn : 2 ≤ n) (ha : K.Contains a)
    (j : ℕ) (hr : 0 < r) (hz : (pencil a j).eval r = 0) :
    0 < (-1 : ℝ)^j * (pencil a j).eval (-r) := by
  obtain ⟨p, hp, c, hc, rfl⟩ := K.projective_of_contains ha
  have he : pencil (C c * p) j = C c * pencil p j := by
    ext i
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [coeff_C_mul, coeff_even, coeff_even, coeff_C_mul]
      ring
    · rw [coeff_C_mul, coeff_odd, coeff_odd, coeff_C_mul]
      ring
  rw [he, eval_mul, eval_C] at hz ⊢
  rw [mul_left_comm]
  exact mul_pos hc (monic_pencil hp.1 hp.2.1 hn (K.stable_iff_projective.mp hs p hp)
    j hr ((mul_eq_zero.mp hz).resolve_left hc.ne'))

end

end SPR.General.Prescribed
