import SPR.N9.SingleEnclosure.Limit

/-!
# The displacement at the unbounded and the finite cutoff

Use monotonicity of the displacement before rounding. Replacing just
the two numerator factors in the rational bound would lose the
cancellation with the denominator.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof
variable {t : Layout} {v : State} {f : Early}

theorem offset_eq (t : Layout) : t.offset * (t.s + t.u - t.η) = (t.s - t.η) * (t.u - t.η) :=
  div_mul_cancel₀ _ (ne_of_gt (by linarith only [t.sp,t.eu]))

theorem offset_left (t : Layout) : t.offset ≤ t.s - t.η := by
  have he : 0 < t.s + t.u - t.η := by linarith only [t.sp,t.eu]
  apply (mul_le_mul_iff_left₀ he).mp
  linarith only [offset_eq t,mul_pos (sub_pos.mpr t.es) t.sp]

theorem offset_right (t : Layout) : t.offset ≤ t.u - t.η := by
  have he : 0 < t.s + t.u - t.η := by linarith only [t.sp,t.eu]
  apply (mul_le_mul_iff_left₀ he).mp
  linarith only [offset_eq t,mul_pos (sub_pos.mpr t.eu) (one_pos.trans t.up)]

theorem offset_inc {G e : ℝ} (hg : t.s ≤ G) (he : e ≤ t.η) (hu : t.u ≤ 2) :
    t.offset * (G + 2 - e) ≤ (G - e) * (2 - e) := by
  have hp := sub_nonneg.mpr hg
  have hh := sub_nonneg.mpr (sub_le_sub hu he)
  have h₁ := mul_le_mul_of_nonneg_right (offset_left t) hh
  have h₂ := mul_le_mul_of_nonneg_right (offset_right t) hp
  linarith only [offset_eq t,h₁,h₂,mul_nonneg hp hh,
    mul_nonneg (sub_nonneg.mpr he) (by linarith only [he,t.ew] : 0 ≤ 2 - e)]

def finite (v : State) (f : Early) :=
  divU (mulU (f.G - v.e) (2 * scale - v.e)) (f.G + 2 * scale - v.e)

theorem two_eq : val (2 * scale) = 2 := by rw [twice,unit,mul_one]

theorem offset_F (a : Fits v t) (h : First f t) (hu : t.u ≤ 2) :
    t.offset ≤ val (finite v f) := by
  have hp : 0 < val f.G + 2 - val v.e := by linarith only [h.G,t.sp,a.e,t.ew]
  have he : val (f.G + 2 * scale - v.e) = val f.G + 2 - val v.e := by
    rw [sub,sum,two_eq,max_eq_right hp.le]
  have hx := diff_upper (le_refl (val f.G)) (le_refl (val v.e))
  have hy := diff_upper two_eq.ge (le_refl (val v.e))
  refine le_trans ?_ (div_upper _ (hp.trans_eq he.symm))
  rw [he,le_div_iff₀ hp]
  exact (offset_inc h.G a.e hu).trans (prod_upper hx hy (by linarith only [a.e,t.ew]))

end SPR.N9.SingleEnclosure
end
