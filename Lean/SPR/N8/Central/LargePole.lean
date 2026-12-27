import SPR.N8.Central.Secants

/-!
# Large left residue at the first weak even root

One change of argument of the symmetric divided difference is positive
when the residue exceeds the corresponding three-factor product.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

variable {p : ℝ[X]} {r n a b x y t : ℝ}

theorem flip_sec (p : ℝ[X]) (r n a b : ℝ) : sec p r n a b = sec p r n b a := by
  unfold sec
  ring

private theorem increase (hv : 0 ≤ V p r n) (hr : r < a) (hab : a < b) (hn : b < n)
    (ht : r < t) (htn : t < n) (h : (a - r) * (b - r) * (t - r) < U p r n) :
    sec p r n a t < sec p r n b t := by
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr (hr.trans hab)
  have h₃ := sub_pos.mpr ht
  have h₄ := sub_pos.mpr hn
  have h₅ := sub_pos.mpr htn
  have h₆ := sub_pos.mpr (hab.trans hn)
  have hm : b-a < U p r n/((a-r)*(t-r)) - U p r n/((b-r)*(t-r)) := by
    field_simp
    linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hab)]
  have hk := div_le_div_of_nonneg_left hv (mul_pos h₄ h₅)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hab.le n) h₅.le)
  unfold sec
  linarith only [hm,hk]

theorem sec_order (hv : 0 ≤ V p r n) (hr : r < a) (hab : a < b)
    (hx : b < x) (hy : x < y) (hn : y < n)
    (h : (x - r) * (y - r) * (y - r) < U p r n) :
    sec p r n a a < sec p r n a b ∧ sec p r n a b < sec p r n b b ∧
      sec p r n b b < sec p r n x y := by
  have h₁ := hr.trans hab
  have h₂ := h₁.trans hx
  have h₃ := h₂.trans hy
  have h₄ := hy.trans hn
  have h₅ := hx.trans h₄
  have h₆ := hab.trans h₅
  have ha := sub_pos.mpr hr
  have hb := sub_pos.mpr h₁
  have hc := sub_pos.mpr h₂
  have hd := sub_pos.mpr h₃
  have e := hab.trans hx
  have f := hx.trans hy
  have g := hab.trans f
  refine ⟨?_,increase hv hr hab h₅ h₁ h₅ ?_,?_⟩
  · rw [flip_sec p r n a b]
    exact increase hv hr hab h₅ hr h₆ (lt_of_le_of_lt (by gcongr) h)
  · exact lt_of_le_of_lt (by gcongr) h
  · have hk := increase hv h₁ hx h₄ h₁ h₅ (lt_of_le_of_lt (by gcongr) h)
    rw [flip_sec p r n x b] at hk
    rw [flip_sec p r n x y]
    exact hk.trans (increase hv h₁ f hn h₂ h₄ (lt_of_le_of_lt (by gcongr) h))

end
end SPR.N8.Central
