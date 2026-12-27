import SPR.N6.Algebra.Tail.UpperRatio.Signs
import SPR.N6.Algebra.Tail.UpperRatio.WidthScale

/-! A single subdivision of a homogeneous quadratic covers both closed
frequency bands. Zero projective coordinates and equal side gaps are allowed. -/
namespace SPR.N6.Tail.UpperRatio

private theorem subdivide (p : Quad ℝ) {T H u v : ℝ} (hT : 0 < T) (hH : 0 ≤ H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p.constant) (hr : 0 ≤ p.square)
    (hleft : 0 ≤ entry p T H .before) (hcut : 0 ≤ entry p T H .contact)
    (hright : 0 ≤ entry p T H .after) : 0 ≤ p.eval u v := by
  by_cases h : H*v ≤ T*u
  · have hs := add_nonneg (mul_nonneg hp (sq_nonneg (T*u-H*v)))
      (add_nonneg (mul_nonneg (mul_nonneg hleft hv) (sub_nonneg.mpr h))
        (mul_nonneg hcut (sq_nonneg v)))
    have heq : T^2*p.eval u v =
        p.constant*(T*u-H*v)^2 + (entry p T H .before*v*(T*u-H*v) +
        entry p T H .contact*v^2) := by unfold Quad.eval entry; ring
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hT)).mp (heq ▸ hs)
  · have hd := sub_nonneg.mpr (le_of_not_ge h)
    have hpH : 0 < H := lt_of_le_of_ne hH (by
      intro hz
      rw [← hz, zero_mul] at h
      exact h (mul_nonneg hT.le hu))
    have hs := add_nonneg (mul_nonneg hcut (sq_nonneg u))
      (add_nonneg (mul_nonneg (mul_nonneg hright hu) hd)
        (mul_nonneg hr (sq_nonneg (H*v-T*u))))
    have heq : H^2*p.eval u v =
        entry p T H .contact*u^2 + (entry p T H .after*u*(H*v-T*u) +
        p.square*(H*v-T*u)^2) := by unfold Quad.eval entry; ring
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hpH)).mp (heq ▸ hs)

/-- Both tail quadratics on the complete closed width orthant in normalized gaps. -/
theorem normalized_sign (low leftLarge : Bool) {A k f x y z u v : ℝ}
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let e := if leftLarge then 1+k else 1
    let g := if leftLarge then 1 else 1+k
    0 ≤ (quadratic low A e f g (widths A e f g x y z)).eval u v := by
  let e : ℝ := if leftLarge then 1+k else 1
  let g : ℝ := if leftLarge then 1 else 1+k
  change 0 ≤ (quadratic low A e f g (widths A e f g x y z)).eval u v
  apply width_orthant low A e f g u v _ hx hy hz
  intro a b ha hb
  let p := quadratic low A e f g (widths A e f g 1 a b)
  let H := if low then (A+e)*k else k
  have hh (i : Entry) (hi : needed low leftLarge i) : 0 ≤ entry p (2+k) H i :=
    chart_nonnegative low leftLarge i hi hA hk hf ha hb
  have hp := hh .constant rfl
  have hr := hh .square rfl
  by_cases hc : cut low leftLarge = true
  · have he : 0 ≤ e := by dsimp [e]; split <;> positivity
    have hH : 0 ≤ H := by dsimp [H]; split <;> positivity
    exact subdivide p (by positivity : 0 < 2+k) hH hu hv hp hr
      (hh .before hc) (hh .contact hc) (hh .after hc)
  · have hq := hh .linear (by simpa [needed] using hc)
    exact add_nonneg (add_nonneg (mul_nonneg hp (sq_nonneg u))
      (mul_nonneg (mul_nonneg hq hu) hv)) (mul_nonneg hr (sq_nonneg v))

end SPR.N6.Tail.UpperRatio
