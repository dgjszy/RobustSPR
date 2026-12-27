import SPR.General.FixedFactor.Capacity
import SPR.General.Lift.Exception

/-!
# Two directions yield every prescribed negative real pole

If h and p solve the upper and lower relaxations, form c h - X p,
choosing c > 0 so that the polynomial vanishes at r > 0. Division
by r-X then solves the correlated family (X+r)K. Its value at -r
has the sign of the symmetric determinant of the original pair.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n : ℕ} {K : RawBox n} {r : ℝ} {f g h p : ℝ[X]}

/-- A polynomial for a prescribed simple pole. -/
def Works (K : RawBox n) (r : ℝ) (f : ℝ[X]) : Prop :=
  f.natDegree = n + 1 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe ((X + C r) * a) f w

theorem factor_stable (hr : 0 < r) : IsHurwitz (X + C r) := by
  intro z hz
  have h : z + (r : ℂ) = 0 := by simpa [IsRoot, eval_map] using hz
  rw [eq_neg_of_add_eq_zero_left h, Complex.neg_re, Complex.ofReal_re]
  exact neg_neg_of_pos hr

theorem linear_iff : FixedFactor.Solved K (X + C r) ↔ ∃ f, Works K r f := by
  simp only [FixedFactor.Solved, natDegree_X_add_C, Works]

private theorem pair (a : ℝ[X]) (w : ℝ) {c : ℝ}
    (he : (C r - X) * f = C c * h - X * p) :
    Segment.pairing ((X + C r) * a) f w =
      c * Segment.pairing a h w + Segment.pairing (X * a) p w := by
  have hh := congrArg (fun x ↦ Segment.pairing a x w) he
  simp only [Segment.pairing, Segment.value, eval₂_mul, eval₂_X, eval₂_C, eval₂_sub,
    eval₂_add, Complex.coe_algebraMap, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hh ⊢
  linear_combination hh

/-- Construction with the exact signed residual at the cancelled point. -/
theorem construct (hr : 0 < r) (hs : K.Stable)
    (hh : RawBox.Positive n h) (hp : RawBox.Positive n p)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w)
    (pw : ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < ratioRe (X * a) p w) :
    ∃ f, Works K r f ∧ 2 * h.eval r * f.eval (-r) =
      p.eval r * h.eval (-r) + p.eval (-r) * h.eval r := by
  let c := r * p.eval r / h.eval r
  have hc : 0 < c := div_pos (mul_pos hr (hp.real_pos r hr)) (hh.real_pos r hr)
  have he : c * h.eval r = r * p.eval r := div_mul_cancel₀ _ (hh.real_pos r hr).ne'
  have hz : (X * p - C c * h).IsRoot r := by simp [IsRoot, he]
  obtain ⟨f, hf⟩ := dvd_iff_isRoot.mpr hz
  have hi : (C r - X) * f = C c * h - X * p := by
    rw [← neg_sub X, neg_mul, ← hf, neg_sub]
  have ht : (X * p).natDegree = n + 2 := by
    rw [natDegree_X_mul (leadingCoeff_ne_zero.mp hp.top.ne'), hp.degree]
  have hd : (C c * h).natDegree = n + 1 := by rw [natDegree_C_mul hc.ne', hh.degree]
  have htop : (X * p - C c * h).natDegree = n + 2 :=
    (natDegree_sub_eq_left_of_natDegree_lt (hd.trans_lt (by omega))).trans ht
  have hnz : f ≠ 0 := by intro heq; simp [hf, heq] at htop
  rw [hf, natDegree_mul (X_sub_C_ne_zero _) hnz, natDegree_X_sub_C] at htop
  refine ⟨f, ⟨by omega, ?_⟩, ?_⟩
  · intro a ha
    apply (Segment.frequencySPR_iff_pairing_pos
      (Polytope.hurwitz_mul (hs _ ha) (factor_stable hr))).mpr
    intro w
    have hq : 0 ≤ Segment.pairing (X * a) p w := by
      by_cases h0 : w = 0
      · simp [h0, Segment.pairing, Segment.value]
      have hu := pw a ha w h0
      change 0 < (Segment.value p (axis w) / Segment.value (X * a) (axis w)).re at hu
      unfold axis at hu
      rw [Segment.real_ratio] at hu
      exact ((div_pos_iff.mp hu).resolve_right
        (fun e ↦ e.2.not_ge (Complex.normSq_nonneg _))).1.le
    rw [pair a w hi]
    exact add_pos_of_pos_of_nonneg (mul_pos hc
      ((Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mp (hw a ha) w)) hq
  · have hx := congrArg (eval (-r)) hi
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hx
    apply mul_left_cancel₀ hr.ne'
    linear_combination h.eval r * hx + h.eval (-r) * he

theorem negative_of_solved (hr : 0 < r) (hs : K.Stable) (hK : K.Solved) :
    ∃ f, Works K r f ∧ f.eval (-r) < 0 := by
  obtain ⟨h, p, hh, hp, hw, pw, he, ht⟩ := RawBox.compatible_of_solved hs hr hK
  obtain ⟨f, hf, hm⟩ := construct hr hs hh hp hw pw
  refine ⟨f, hf, neg_of_mul_neg_right ?_ (mul_pos zero_lt_two (hh.real_pos r hr)).le⟩
  rw [hm, he]
  linarith only [mul_neg_of_neg_of_pos ht (hh.real_pos r hr)]

theorem positive_of_apart (hr : 0 < r) (hs : K.Stable) (hi : K.Incompatible) :
    ∃ f, Works K r f ∧ 0 < f.eval (-r) := by
  obtain ⟨h, hh, hw⟩ := hi.high
  obtain ⟨p, hp, pw⟩ := hi.low
  obtain ⟨f, hf, hm⟩ := construct hr hs hh hp hw pw
  have ht := hi.apart h p hh hp hw pw r hr
  exact ⟨f, hf, pos_of_mul_pos_right (hm.trans_gt ht)
    (mul_pos zero_lt_two (hh.real_pos r hr)).le⟩

end

end SPR.General.Prescribed
