import SPR.N9.Chord66.Touch

/-!
# A finite derivative estimate with no loss as the readings coalesce
-/
namespace SPR.N9.Chord66
noncomputable section

open SPR.N8.Fourth (Rate)
open Quartet

namespace Link

variable {u v β w : ℝ} {f g C : ℝ → ℝ}

/-- The second term of the bound can be retained with a larger denominator
than 2(w-v). This version keeps the exact two-node sum. -/
theorem sharp (h : Link u v β f g) (hv : u < v)
    (hc : DifferentiableAt ℝ C v)
    (he : ∀ t, g t*(w-t)-f t = (t-u)*(t-v)*C t) :
    -(g v)*((w-u)+(w-v)+(u-β)) ≤ (v-β)*((w-u)+(w-v))*C v := by
  obtain ⟨a,b,hk,hd⟩ := h.remainder hv hc he
  have h₁ := mul_le_mul_of_nonneg_right hk h.fv.le
  have hx : f v = g v*(w-v) := (sub_eq_zero.mp (by simpa using he v)).symm
  rw [hx] at hd h₁
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  linear_combination h₁ - (v-β)*((w-u)+(w-v))*hd

theorem bound (h : Link u v β f g) (hb : β < u) (hv : u < v) (hw : v < w)
    (hc : DifferentiableAt ℝ C v)
    (he : ∀ t, g t*(w-t)-f t = (t-u)*(t-v)*C t) :
    -(f v)*(1/(w-v))*(1+(u-β)/(2*(w-v))) ≤ (v-β)*C v := by
  have h₀ := h.sharp hv hc he
  have hx : f v = g v*(w-v) := (sub_eq_zero.mp (by simpa using he v)).symm
  rw [hx]
  have ht := sub_pos.mpr hw
  apply le_of_mul_le_mul_left _ (add_pos (sub_pos.mpr (hv.trans hw)) ht)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₀ ht.le,
    mul_pos (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hb)) h.gv]

end Link

end
end SPR.N9.Chord66
