import SPR.General.Prescribed.Linear
import SPR.General.WeakNumeratorDegree

/-!
# No more than one extra degree survives in a half-plane limit

Use the cleared real part even in the limit. If the degree excess is
at least two, a ray in the open right half-plane makes its leading term
negative. Reciprocal evaluation at zero avoids growth estimates.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n : ℕ} {a f g : ℝ[X]}

/-- The cleared real-part test, now at arbitrary complex points. -/
def dot (z w : ℂ) : ℝ := (z * star w).re

def Pass (a f : ℝ[X]) : Prop :=
  ∀ z : ℂ, 0 ≤ z.re → 0 ≤ dot (Segment.value f z) (Segment.value a z)

theorem dot_mul (x y z : ℂ) :
    dot (x * z) (y * z) = dot x y * Complex.normSq z := by
  unfold dot
  rw [star_mul, ← mul_assoc, mul_assoc x, Complex.star_def, Complex.mul_conj,
    mul_comm _ (starRingEnd ℂ y), ← mul_assoc, Complex.re_mul_ofReal, mul_comm _ x]

theorem dot_scale (x y : ℂ) (r : ℝ) : dot x ((r : ℂ) * y) = r * dot x y := by
  simp [dot, Complex.mul_re, Complex.mul_im]
  ring

theorem dot_scale_left (x y : ℂ) (r : ℝ) : dot ((r : ℂ) * x) y = r * dot x y := by
  rw [dot, mul_assoc, Complex.re_ofReal_mul, dot]

theorem dot_sign {x y : ℂ} (h : 0 < (x / y).re) : 0 < dot x y := by
  have he : (x / y).re = dot x y / Complex.normSq y := by
    simp [dot, Complex.div_re, Complex.mul_re, ← add_div]
  rw [he] at h
  exact ((div_pos_iff.mp h).resolve_right (fun e ↦ e.2.not_ge (Complex.normSq_nonneg _))).1

private theorem at_zero (p : ℝ[X]) :
    Segment.value (reflect p.natDegree p) 0 = (p.leadingCoeff : ℂ) := by
  simp [Segment.value, coeff_reflect]

private theorem reverse_value (p : ℝ[X]) {x : ℂ} (hx : x ≠ 0) :
    Segment.value (reflect p.natDegree p) x = Segment.value p x⁻¹ * x ^ p.natDegree := by
  rw [← RawBox.value_flip le_rfl (inv_ne_zero hx), inv_inv, inv_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- The limit may be improper, but only by one degree. -/
theorem degree_bound (ha : 0 < a.leadingCoeff) (hf : 0 < f.leadingCoeff) (hp : Pass a f) :
    f.natDegree ≤ a.natDegree + 1 := by
  by_contra! he
  let d := f.natDegree - a.natDegree
  have hd : 2 ≤ d := by unfold d; omega
  obtain ⟨z, hz, _, heq⟩ := exists_right_ray_pow_neg_one hd
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hneg : (z ^ d).re < 0 := by
    have hh : z ^ d = -z⁻¹ := by
      rw [← neg_one_mul, ← heq, pow_succ, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    rw [hh, Complex.neg_re, Complex.inv_re]
    exact neg_neg_of_pos (div_pos hz (Complex.normSq_pos.mpr hn))
  let F (x : ℝ) := Segment.value (reflect f.natDegree f) (x * z)
  let A (x : ℝ) := Segment.value (reflect a.natDegree a) (x * z)
  have hc : Continuous (fun x : ℝ ↦ dot (F x) (A x * z^d)) := by
    have hF : Continuous F := (show Continuous (Segment.value (reflect f.natDegree f))
      from Polynomial.continuous_eval₂ _ _).comp (show Continuous (fun x : ℝ ↦
        (x : ℂ) * z) by fun_prop)
    have hA : Continuous A := (show Continuous (Segment.value (reflect a.natDegree a))
      from Polynomial.continuous_eval₂ _ _).comp (show Continuous (fun x : ℝ ↦
        (x : ℂ) * z) by fun_prop)
    unfold dot
    fun_prop
  have hnonneg : 0 ≤ dot (F 0) (A 0 * z^d) := by
    have hz' : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
    refine (isClosed_le (continuous_const (y := 0)) hc).closure_subset (closure_mono ?_ hz')
    intro x hx
    change 0 < x at hx
    let w : ℂ := x * z
    have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hx.ne') hn
    have ht : 0 < w.re := by simpa [w] using mul_pos hx hz
    have hu := hp w⁻¹ (by rw [Complex.inv_re]; exact div_nonneg ht.le (Complex.normSq_nonneg _))
    change 0 ≤ dot (F x) (A x * z^d)
    apply nonneg_of_mul_nonneg_right _ (pow_pos hx d)
    rw [← dot_scale, Complex.ofReal_pow]
    have hid : (x : ℂ)^d * (A x * z^d) = Segment.value a w⁻¹ * w^f.natDegree := by
      change (x : ℂ)^d * (Segment.value (reflect a.natDegree a) w * z^d) = _
      rw [reverse_value a hw, show f.natDegree = a.natDegree + d by unfold d; omega,
        pow_add, show w^d = (x : ℂ)^d * z^d from mul_pow ..]
      ring
    rw [hid, show F x = Segment.value f w⁻¹ * w^f.natDegree from reverse_value f hw, dot_mul]
    exact mul_nonneg hu (Complex.normSq_nonneg _)
  simp only [F, A, Complex.ofReal_zero, zero_mul, at_zero, dot_scale] at hnonneg
  have hdot : dot (f.leadingCoeff : ℂ) (z^d) = f.leadingCoeff * (z^d).re := by
    rw [dot, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
  exact (mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg hf hneg)).not_ge
    (by rwa [← hdot])

end

end SPR.General.Prescribed
