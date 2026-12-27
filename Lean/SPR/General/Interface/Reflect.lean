import SPR.General.Lift.Reversal
import SPR.General.ContactAxes

/-!
# One excess degree and the reversed constant

Reflection transforms a numerator of degree at most n + 1 into a
polynomial together with one Laurent term. The condition at frequency
zero is recovered by continuity and does not require division there.
-/

namespace SPR.General.Interface

open Polynomial WideBoxes RadiusBound

variable {n : ℕ} {K : RawBox n} {a f : ℝ[X]}

/-- The finite pairing after removing the pole, including zero frequency. -/
noncomputable def adjusted (a d : ℝ[X]) (r w : ℝ) : ℝ :=
  Segment.pairing a d w - r * (oddAxis a).eval (w^2)

theorem at_zero (a d : ℝ[X]) (r : ℝ) :
    adjusted a d r 0 = d.coeff 0 * a.coeff 0 - r * a.coeff 1 := by
  simp only [adjusted, pairing_axes, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_mul, add_zero, ← coeff_zero_eq_eval_zero, coeff_evenAxis, coeff_oddAxis,
    mul_zero, pow_zero, one_mul, zero_add]

theorem pole (a f : ℝ[X]) (w : ℝ) :
    Segment.pairing (X * a) f w = w^2 * adjusted a f.divX (f.coeff 0) w := by
  have h : Segment.pairing (X * a) (X * f.divX + C (f.coeff 0)) w =
      w^2 * adjusted a f.divX (f.coeff 0) w := by
    unfold adjusted
    have hh := value_oddAxis a w
    simp only [Segment.pairing, Segment.value, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
      Complex.coe_algebraMap, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] at hh ⊢
    rw [hh]
    ring
  simpa only [X_mul_divX_add] using h

theorem reflect_succ (ha : a.natDegree ≤ n) :
    reflect (n + 1) a = X * reflect n a := by
  ext i
  cases i with
  | zero =>
    rw [coeff_reflect, revAt_zero, mul_coeff_zero, coeff_X_zero, zero_mul,
      coeff_eq_zero_of_natDegree_lt (by omega)]
  | succ i =>
    rw [coeff_X_mul, coeff_reflect, coeff_reflect]
    by_cases h : i ≤ n
    · rw [revAt_le h, revAt_le (Nat.succ_le_succ h), Nat.succ_sub_succ_eq_sub]
    · rw [revAt_eq_self_of_lt (show n + 1 < i + 1 by omega),
        revAt_eq_self_of_lt (show n < i by omega),
        coeff_eq_zero_of_natDegree_lt (show a.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show a.natDegree < i + 1 by omega)]

theorem read (hd : f.natDegree ≤ n + 1)
    (hf : ∀ b, K.flip.Contains b → ∀ w : ℝ, 0 < ratioRe b f w)
    (ha : K.Contains a) {w : ℝ} (hw : w ≠ 0) :
    0 < adjusted a (reflect (n + 1) f).divX (f.coeff (n + 1)) w := by
  have ha' := RawBox.mem_flip ha
  have hd' : (reflect (n + 1) f).natDegree ≤ n + 1 :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  have hz : 0 < ratioRe (X * a) (reflect (n + 1) f) w := by
    have hdeg : (X * a).natDegree ≤ n + 1 := (natDegree_mul_le ..).trans (by
      rw [natDegree_X, ha.1, add_comm])
    have he : reflect (n + 1) (X * a) = reflect n a := by
      have h := reflect_succ ha'.1.le
      rw [reflect_reflect] at h
      rw [← h, reflect_reflect]
    rw [RawBox.ratio_flip hdeg hd' hw, he, reflect_reflect]
    exact hf _ ha' _
  change 0 < (Segment.value (reflect (n + 1) f) (Complex.I * (w : ℂ)) /
    Segment.value (X * a) (Complex.I * (w : ℂ))).re at hz
  rw [Segment.real_ratio, pole, coeff_reflect, revAt_zero] at hz
  rw [div_eq_mul_inv] at hz
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hz
    (inv_nonneg.mpr (Complex.normSq_nonneg _))) (sq_nonneg _)

theorem zero_bound {r : ℝ} {d : ℝ[X]}
    (h : ∀ w : ℝ, w ≠ 0 → 0 < adjusted a d r w) :
    r * a.coeff 1 ≤ d.coeff 0 * a.coeff 0 := by
  have hc : Continuous (adjusted a d r) := by
    simp only [funext (fun w ↦ show adjusted a d r w =
      (evenAxis d).eval (w^2) * (evenAxis a).eval (w^2) +
      w^2 * (oddAxis d).eval (w^2) * (oddAxis a).eval (w^2) - r * (oddAxis a).eval (w^2)
      by rw [adjusted, pairing_axes])]
    fun_prop
  have he : Set.Ioi (0 : ℝ) ⊆ {w | 0 ≤ adjusted a d r w} :=
    fun w hw ↦ (h w (ne_of_gt hw)).le
  have h₀ := closure_minimal he (isClosed_le continuous_const hc)
  rw [closure_Ioi] at h₀
  have hh : 0 ≤ adjusted a d r 0 := h₀ (Set.self_mem_Ici)
  rwa [at_zero, sub_nonneg] at hh

end SPR.General.Interface
