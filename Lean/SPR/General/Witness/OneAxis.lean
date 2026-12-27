import SPR.General.Witness.OpenAxis
import SPR.General.Success.Adjacent

/-!
# A zero at a frequency with room in just one coordinate

For a nonzero weak numerator, a zero on the imaginary axis away from
the origin is impossible when both denominator parities vary. If the
pairing vanishes where a single coefficient can still move both ways,
the first derivative identities force that forbidden numerator zero.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Complex RadiusBound Set
open scoped Topology

variable {n : ℕ} {K : RawBox n}

private theorem annihilator (hs : K.Stable) (hf : ¬ K.Solved) (hn : 1 ≤ n)
    {w : ℝ} (hw : w ≠ 0) (D : ℂ)
    (h : ∀ a, K.Contains a → (D * star (Segment.value a (axis w))).re = 0) : D = 0 := by
  have part (j : Fin (n + 1)) (hj : K.lower j < K.upper j) :
      (D * star (axis w ^ (j : ℕ))).re = 0 := by
    have hl := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
    have hu : K.Contains (polynomial (Function.update K.lower j (K.upper j))) := by
      apply K.contains_polynomial
      intro i
      by_cases hi : i = j
      · subst i
        simpa using And.intro (K.ordered j) (le_refl (K.upper j))
      · rw [Function.update_of_ne hi]
        exact ⟨le_rfl, K.ordered i⟩
    have hz := congrArg₂ (· - ·) (h _ hu) (h _ hl)
    dsimp only at hz
    rw [← sub_re, ← mul_sub, ← star_sub, replace_power, star_mul,
      show star ((K.upper j - K.lower j : ℝ) : ℂ) = _ from Complex.conj_ofReal _,
      ← mul_assoc, mul_comm _ ((K.upper j - K.lower j : ℝ) : ℂ),
      Complex.re_ofReal_mul, sub_self] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hj.ne')
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := both_parities hn hs hf
  have he := part i hi'
  have ho := part j hj'
  have hne (d : ℕ) := pow_ne_zero d (neg_ne_zero.mpr (pow_ne_zero 2 hw))
  rw [axis_pow_even hi] at he
  rw [axis_pow_odd hj] at ho
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, Complex.neg_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add,
    mul_neg, neg_mul, one_mul, zero_sub, neg_neg] at he ho
  exact Complex.ext ((mul_eq_zero.mp he).resolve_right (hne _))
    ((mul_eq_zero.mp ho).resolve_right (mul_ne_zero (hne _) hw))

/-- On a failed box a nonzero weak numerator cannot vanish at any positive
or negative frequency. The argument also allows one extra numerator degree. -/
theorem no_axis_root (hs : K.Stable) (hf : ¬ K.Solved) (hn : 1 ≤ n)
    {b : ℝ[X]} (hb : b ≠ 0) (hd : b.natDegree ≤ n + 1) (ht : 0 ≤ b.coeff (n + 1))
    (hw : ∀ a, K.Contains a → ∀ w, 0 ≤ Segment.pairing a b w)
    {w : ℝ} (hne : w ≠ 0) : Segment.value b (axis w) ≠ 0 := by
  intro hzero
  let B := b.map Complex.ofRealHom
  have hD := annihilator hs hf hn hne (B.derivative.eval (axis w) * I)
    (fun q hq ↦ stationary hzero (hw q hq))
  have hd0 := (mul_eq_zero.mp hD).resolve_right I_ne_zero
  have hbB : B ≠ 0 := (Polynomial.map_ne_zero_iff ofReal_injective).mpr hb
  let a := polynomial K.lower
  have ha : K.Contains a := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have haA : (a.map Complex.ofRealHom).eval (axis w) ≠ 0 := by
    rw [eval_map]
    exact Segment.value_ne_zero (hs a ha) (by simp [axis])
  have hM := rootMultiplicity_le_one_of_positive_ratio hbB (by simp [axis]) haA
    (fun z hh ↦ by simpa only [B, eval_map] using
      high_interior hs ha hb hd ht (hw _ ha) hh)
  have hR : B.IsRoot (axis w) := by simpa [IsRoot, B, eval_map] using hzero
  exact hM.not_gt ((one_lt_rootMultiplicity_iff_isRoot hbB).mpr ⟨hR, hd0⟩)

private theorem stationary_polynomial {p : ℝ[X]} {t : ℝ} (ht : 0 < t)
    (hp : ∀ x, 0 < x → 0 ≤ p.eval x) (hz : p.eval t = 0) :
    p.derivative.eval t = 0 := by
  have hmin : IsLocalMin (fun x ↦ p.eval x) t := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [hz]
    exact hp x hx
  exact hmin.hasDerivAt_eq_zero (p.hasDerivAt t)

/-- Algebraic form of the contact argument. Only the F-axis moves. -/
private theorem moved_zero {P Q F G H : ℝ[X]} {t l u : ℝ} (ht : 0 < t)
    (hl : l < 0) (hu : 0 < u) (hH : H.eval t ≠ 0)
    (hg : G.eval t = 0 → G.derivative.eval t ≠ 0)
    (hp : ∀ x, 0 < x → 0 ≤ (P * F + Q * G).eval x)
    (h : ∀ r ∈ Icc l u, ∀ x, 0 < x → 0 ≤ (P * F + Q * G + C r * P * H).eval x)
    (hz : (P * F + Q * G).eval t = 0) : P.eval t = 0 ∧ Q.eval t = 0 := by
  have hsign (r) (hr : r ∈ Icc l u) : 0 ≤ r * (P.eval t * H.eval t) := by
    simpa only [eval_add, hz, eval_mul, eval_C, zero_add, mul_assoc] using h r hr t ht
  have hlu := hl.le.trans hu.le
  have hzero : P.eval t * H.eval t = 0 :=
    le_antisymm (nonpos_of_mul_nonneg_right (hsign l ⟨le_rfl, hlu⟩) hl)
      (nonneg_of_mul_nonneg_right (hsign u ⟨hlu, le_rfl⟩) hu)
  have hP := (mul_eq_zero.mp hzero).resolve_right hH
  have hd := stationary_polynomial ht hp hz
  have hdu := stationary_polynomial ht (h u ⟨hlu, le_rfl⟩) (by
    rw [eval_add, hz, eval_mul, eval_mul, hP, mul_zero, zero_mul, zero_add])
  rw [derivative_add, eval_add, hd, zero_add] at hdu
  simp only [derivative_mul, eval_add, eval_mul, eval_C, hP, mul_zero,
    zero_mul, add_zero, zero_add] at hdu
  have hP' : P.derivative.eval t = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hdu).resolve_right hH)).resolve_left hu.ne'
  refine ⟨hP, ?_⟩
  by_contra hq
  simp only [eval_add, eval_mul, hP, zero_mul, zero_add] at hz
  have hG := (mul_eq_zero.mp hz).resolve_left hq
  simp only [derivative_add, derivative_mul, eval_add, eval_mul, hP, hP', hG, zero_mul,
    mul_zero, zero_add] at hd
  exact mul_ne_zero hq (hg hG) hd


/-- Varying coefficient j adds one known monomial to a single axis. -/
theorem shifted_pairing {a : ℝ[X]} (ha : K.Contains a) (b : ℝ[X])
    (j : Fin (n + 1)) (r : ℝ) (w : ℝ) :
    let x : RowSpace n := fun i ↦ a.coeff i
    let p := polynomial (Function.update x j (x j + r))
    Segment.pairing p b w = Segment.pairing a b w +
      r * (if (j : ℕ) % 2 = 0 then (evenAxis b).eval (w^2)
        else w^2 * (oddAxis b).eval (w^2)) * (-(w^2)) ^ ((j : ℕ) / 2) := by
  intro x p
  have hx : polynomial x = a := numeratorPoly_eq_of_degree ha.1.le
  have hv := replace_power x j (x j + r) (axis w)
  rw [hx, add_sub_cancel_left] at hv
  apply sub_eq_iff_eq_add'.mp
  change (Segment.value b (axis w) * star (Segment.value p (axis w))).re -
    (Segment.value b (axis w) * star (Segment.value a (axis w))).re = _
  rw [← sub_re, ← mul_sub, ← star_sub]
  unfold p
  rw [hv]
  by_cases hj : (j : ℕ) % 2 = 0
  · rw [if_pos hj, axis_pow_even hj]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      ofReal_re, ofReal_im, axis, value_evenAxis]
    ring
  · rw [if_neg hj, axis_pow_odd (show (j : ℕ) % 2 = 1 by omega)]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, ofReal_re, ofReal_im, Complex.neg_re, Complex.neg_im, I_re, I_im,
      axis, value_oddAxis]
    ring

/-- If a coordinate may vary in both directions at a positive-frequency
contact, the numerator value has to vanish. -/
theorem zero_of_room (hs : K.Stable) (hn : 2 ≤ n) {b a : ℝ[X]}
    (hw : ∀ p, K.Contains p → ∀ w, 0 ≤ Segment.pairing p b w)
    (ha : K.Contains a) (j : Fin (n + 1))
    (hl : K.lower j < a.coeff j) (hu : a.coeff j < K.upper j)
    {w : ℝ} (hne : w ≠ 0) (hz : Segment.pairing a b w = 0) :
    Segment.value b (axis w) = 0 := by
  let P := evenAxis b
  let Q := X * oddAxis b
  let F := evenAxis a
  let G := oddAxis a
  let H : ℝ[X] := (-X) ^ ((j : ℕ) / 2)
  let l := K.lower j - a.coeff j
  let u := K.upper j - a.coeff j
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ (P * F + Q * G).eval t := by
    have h := hw a ha (Real.sqrt t)
    simpa only [P, Q, F, G, eval_add, eval_mul, eval_X, pairing_axes, Real.sq_sqrt ht.le] using h
  have hall (r) (hr : r ∈ Icc l u) (t : ℝ) (ht : 0 < t) :
      0 ≤ (P * F + Q * G + C r * (if (j : ℕ) % 2 = 0 then P else Q) * H).eval t := by
    let x : RowSpace n := fun i ↦ a.coeff i
    have ha' : K.Contains (polynomial (Function.update x j (x j + r))) := by
      apply K.contains_polynomial
      intro i
      by_cases hi : i = j
      · subst i
        rw [Function.update_self]
        change K.lower j - a.coeff j ≤ r ∧ r ≤ K.upper j - a.coeff j at hr
        dsimp only [x]
        constructor <;> linarith
      · rw [Function.update_of_ne hi]
        exact ha.2 i
    have h := hw _ ha' (Real.sqrt t)
    rw [shifted_pairing ha, pairing_axes, Real.sq_sqrt ht.le] at h
    split_ifs at h ⊢ <;>
      simpa only [P, Q, F, G, H, eval_add, eval_mul, eval_X, eval_C, eval_pow, eval_neg] using h
  have ht := sq_pos_of_ne_zero hne
  have hH : H.eval (w^2) ≠ 0 := by
    unfold H
    rw [eval_pow, eval_neg, eval_X]
    exact pow_ne_zero _ (neg_ne_zero.mpr ht.ne')
  have he : (P * F + Q * G).eval (w^2) = 0 := by
    simpa only [P, Q, F, G, eval_add, eval_mul, eval_X, pairing_axes] using hz
  have hW := wronskian_raw hs hn ha ht
  change 0 < (axisWronskian F G).eval (w^2) at hW
  simp only [axisWronskian, eval_sub, eval_mul, eval_euler] at hW
  have hboth : P.eval (w^2) = 0 ∧ Q.eval (w^2) = 0 := by
    by_cases hj : (j : ℕ) % 2 = 0
    · simp only [if_pos hj] at hall
      apply moved_zero ht (sub_neg.mpr hl) (sub_pos.mpr hu) hH _ hp hall he
      intro h0 h1
      simp [h0, h1] at hW
    · simp only [if_neg hj] at hall
      have hG : F.eval (w^2) = 0 → F.derivative.eval (w^2) ≠ 0 := by
        intro h0 h1
        simp [h0, h1] at hW
      rw [add_comm (P * F)] at hall hp he
      exact (moved_zero ht (sub_neg.mpr hl) (sub_pos.mpr hu) hH hG hp hall he).symm
  have hQ := hboth.2
  rw [show Q = X * oddAxis b from rfl, eval_mul, eval_X] at hQ
  have ho := (mul_eq_zero.mp hQ).resolve_left ht.ne'
  apply Complex.ext
  · rw [axis, value_evenAxis, zero_re]
    exact hboth.1
  · rw [axis, value_oddAxis, ho, mul_zero, zero_im]

end SPR.General.WideBoxes.RawBox
