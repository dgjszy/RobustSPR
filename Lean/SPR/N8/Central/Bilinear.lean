import SPR.N8.Central.Diagonal

/-!
# Interpolating the price bound on the closed rectangle

Compare to one of the two endpoints by the sign of the slope. The smaller
even root may coincide with the larger, so no division by their gap occurs.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

namespace Layout

variable (A : Layout)

private theorem line {f : ℝ → ℝ} {c x a b : ℝ} (s : ℝ)
    (hs : ∀ y, f x - f y = (x - y) * s) (hx : a ≤ x) (hy : x ≤ b)
    (ha : c ≤ f a) (hb : c ≤ f b) : c ≤ f x := by
  rcases le_total 0 s with hp|hp
  · exact ha.trans (sub_nonneg.mp ((hs a).symm ▸ mul_nonneg (sub_nonneg.mpr hx) hp))
  · exact hb.trans (sub_nonneg.mp ((hs b).symm ▸
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) hp))

theorem small_lam : A.lam < A.u - A.a := by
  rw [lam,div_lt_iff₀ A.den_pos]
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr A.au)
  unfold denom
  linarith only [A.bu]

/-- At p = 0, the first term already suffices. -/
theorem at_zero (hh : A.s - A.b ≤ A.a - A.e) : A.budget ≤ A.price 0 A.i := by
  have h₁ : A.d-A.b+A.lam ≤ (A.d-A.e)*((A.d-A.s)/(A.d-A.u)) := by
    rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr A.ud)]
    linarith only [mul_pos (sub_pos.mpr A.ud) (sub_pos.mpr A.small_lam),
      mul_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr A.ud).le,
      mul_pos (sub_pos.mpr (A.ea.trans A.au)) (sub_pos.mpr A.su)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ A.dp.le
  unfold price part deposit budget
  simp only [sub_zero,mul_zero,zero_mul,zero_div,add_zero]
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (sub_pos.mpr A.ed).le A.dp.le)
      (div_pos (sub_pos.mpr A.sd) (sub_pos.mpr A.ud)).le)
    ((one_le_div (sub_pos.mpr A.vd)).mpr (sub_le_sub_left A.iv.le _)))
  convert h₂ using 1
  ring

theorem at_max (hh : A.s - A.b ≤ A.a - A.e) : A.budget ≤ A.price A.e A.i := by
  apply line (f := A.price A.e)
    (-A.basic/(A.d-A.v) + A.rate*(A.e^2*A.s*A.d^2/(A.u^2*A.v^2)))
    _ A.ui.le A.iv.le
  · rcases le_or_gt (A.v^2) (A.d*A.u) with hi|hi
    · exact A.high hh A.uv.le hi
    · exact A.low hh hi
  · exact A.high hh le_rfl (by rw [sq]; exact mul_le_mul_of_nonneg_right A.vd.le A.vp.le)
  · intro y
    unfold price part deposit basic
    ring

/-- The complete lower bound at the two interior positions p,i. -/
theorem lower (hh : A.s - A.b ≤ A.a - A.e) : A.budget ≤ A.price A.p A.i := by
  refine line (f := fun p => A.price p A.i)
    (-(A.d-A.e)*((A.d-A.s)/(A.d-A.u))*((A.d-A.i)/(A.d-A.v))+
      A.rate*(A.e*A.s*A.i*A.d^2/(A.u^2*A.v^2))) ?_ A.pp.le A.pe (A.at_zero hh) (A.at_max hh)
  intro y
  unfold price part deposit
  ring

end Layout

end
end SPR.N8.Central
