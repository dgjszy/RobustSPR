import SPR.N9.Span45.Place

/-!
# The same four double contacts evaluated at the interior probe
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

open Relay
namespace Probe
variable {L} {t : ℝ} (I : L.Probe t)
include I

theorem rise :
    2 * (step L.v t L.a + step L.v t L.b + step L.v t L.m + step L.v t L.p) <
      growth L.v t L.K := by
  obtain ⟨g,h⟩ := L.k_form
  rw [h.identity]
  let q := quad L.a L.b L.m L.p
  let e := C (L.K.coeff 9) * (X+C g)
  have qne (t : ℝ) (h₁ : L.b < t) (h₂ : t < L.m) : (q^2).eval t ≠ 0 := by
    simp only [eval_pow,q,quad,eval_mul,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (L.ab.trans h₁).ne') (sub_ne_zero.mpr h₁.ne'))
      (sub_ne_zero.mpr h₂.ne)) (sub_ne_zero.mpr (h₂.trans L.mp).ne))
  have ep (t : ℝ) (ht : 0 < t) : 0 < e.eval t := by
    simp only [e,eval_mul,eval_C,eval_add,eval_X]
    exact mul_pos h.lead (add_pos ht h.pos)
  have hu := qne L.v (L.bu.trans L.uv) L.vm
  have hv := qne t (L.bu.trans (L.uv.trans I.vt)) I.tm
  have grow : 0 < growth L.v t e := by
    refine sub_pos.mpr (Real.log_lt_log (ep _ L.vpos) ?_)
    simp only [e,eval_mul,eval_C,eval_add,eval_X]
    exact mul_lt_mul_of_pos_left (add_lt_add_left I.vt _) h.lead
  rw [growth_mul hu hv (ep _ L.vpos).ne' (ep _ I.pos).ne',growth_sq]
  have eq : growth L.v t q = step L.v t L.a + step L.v t L.b + step L.v t L.m + step L.v t L.p := by
    apply four_growth L.ab (L.bu.trans (L.uv.trans L.vm)) L.mp
      (Quintic.Terms.four _ _ _ _).degree
    · simp
    · simp
    · simp
    · simp
    · rw [eval_pow] at hu; exact fun he ↦ hu (by unfold q quad; rw [he]; norm_num)
    · rw [eval_pow] at hv; exact fun he ↦ hv (by unfold q quad; rw [he]; norm_num)
  rw [eq]
  exact lt_add_of_pos_right _ grow

end Probe

end
end SPR.N9.Across45.Layout
