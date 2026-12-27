import SPR.N8.Origin.Quadratic
import SPR.N8.Head.Propagation

/-!
# A strict price at the actual first upper odd root

If the slope of F/(t(f - t)(g - t)) exceeded one, subtracting an
intermediate affine multiple of the denominator would give five
alternating values of a cubic. The physical lower-end sign at c
then makes the bound on the residual strictly stronger.
-/

namespace SPR.N8.Origin

open Polynomial Third

noncomputable section

/-- Product of the two late contact factors. -/
def pair (f g t : ℝ) := (f - t) * (g - t)

variable {x i c j f g k u m b : ℝ} {F : ℝ[X]}

theorem pair_pos (ht : x < f) (hfg : f < g) : 0 < pair f g x :=
  mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans hfg))

/-- The quartic belongs to the actual upper even endpoint. -/
theorem slope (hd : F.natDegree ≤ 4) (ht : F.coeff 4 = 1) (h₀ : 0 < F.eval 0)
    (hf : F.eval f < 0) (hg : 0 < F.eval g)
    (hx : 0 < x) (hxc : x < c) (hcf : c < f) (hfg : f < g) :
    F.eval c / (c * pair f g c) - F.eval x / (x * pair f g x) ≤ c - x := by
  have h₁ := mul_pos hx (pair_pos (hxc.trans hcf) hfg)
  have h₂ := mul_pos (hx.trans hxc) (pair_pos hcf hfg)
  by_contra! hh
  obtain ⟨r,hrx,hrc⟩ := exists_between
    (show F.eval x / (x * pair f g x) - x < F.eval c / (c * pair f g c) - c by linarith only [hh])
  obtain ⟨P,hP,h⟩ := Head.cubic hd 0 f g r
  have he (t : ℝ) : (-P).eval t = (t + r) * (t * pair f g t) - F.eval t := by
    rw [eval_neg,h,ht,pair]
    ring
  have h0 : (-P).eval 0 < 0 := by rw [eval_neg,h]; simpa using h₀
  have h1 : 0 < (-P).eval x := by
    rw [he,sub_pos,← div_lt_iff₀ h₁]
    linarith only [hrx]
  have h2 : (-P).eval c < 0 := by
    rw [he,sub_neg,← lt_div_iff₀ h₂]
    linarith only [hrc]
  have h3 : 0 < (-P).eval f := by simpa [he,pair] using hf
  have h4 : (-P).eval g < 0 := by simpa [he,pair] using hg
  exact h4.not_ge (exterior (by rwa [natDegree_neg]) hx hxc hcf hfg h0 h1 h2 h3).le

/-- Remove the nonpositive real root from a single positive reading. -/
theorem term {t d a y : ℝ} (ht : 0 < t) (hd : 0 < d) (ha : 0 < a)
    (hu : u ≤ 0) (hy : 0 ≤ y) {w : ℝ} (he : a ^ 2 * ((t - u) * y) ≤ d * w) :
    a * y / d ≤ w / (t * a) := by
  rw [div_le_div_iff₀ hd (mul_pos ht ha)]
  have h := mul_nonneg (sq_nonneg a) (mul_nonneg (neg_nonneg.mpr hu) hy)
  linarith only [he,h]

/-- Direct price for the two true upper-even evaluations. -/
theorem price (hd : F.natDegree ≤ 4) (ht : F.coeff 4 = 1) (h₀ : 0 < F.eval 0)
    (hf : F.eval f < 0) (hg : 0 < F.eval g)
    (hx : 0 < x) (hxi : x < i) (hic : i < c) (hcj : c < j) (hjf : j < f)
    (hfg : f < g) (hgk : g < k)
    (hu : u ≤ 0) (hq : ∀ t, 0 < t → 0 ≤ quad m b t)
    (hc : (pair f g c) ^ 2 * ((c - u) * quad m b c) < (c - i) * (j - c) * (k - c) * F.eval c)
    (he : (pair f g x) ^ 2 * ((x - u) * quad m b x) = (i - x) * (j - x) * (k - x) * (-F.eval x)) :
    pair f g c * quad m b c / ((c - i) * (j - c) * (k - c)) +
      pair f g x * quad m b x / ((i - x) * (j - x) * (k - x)) < c - x := by
  have hxc := hxi.trans hic
  have hcf := hcj.trans hjf
  have hck := hcf.trans (hfg.trans hgk)
  have hp := mul_pos (mul_pos (sub_pos.mpr hxi) (sub_pos.mpr (hxc.trans hcj)))
    (sub_pos.mpr (hxc.trans hck))
  have hq' := mul_pos (mul_pos (sub_pos.mpr hic) (sub_pos.mpr hcj)) (sub_pos.mpr hck)
  have h1 := term hx hp (pair_pos (hxc.trans hcf) hfg) hu (hq _ hx) he.le
  have h2 : pair f g c * quad m b c / ((c - i) * (j - c) * (k - c)) <
      F.eval c / (c * pair f g c) := by
    rw [div_lt_div_iff₀ hq' (mul_pos (hx.trans hxc) (pair_pos hcf hfg))]
    have h := mul_nonneg (sq_nonneg (pair f g c))
      (mul_nonneg (neg_nonneg.mpr hu) (hq _ (hx.trans hxc)))
    linarith only [hc,h]
  refine (add_lt_add_of_lt_of_le h2 h1).trans_le ?_
  rw [neg_div,← sub_eq_add_neg]
  exact slope hd ht h₀ hf hg hx hxc hcf hfg

end
end SPR.N8.Origin
