import SPR.N9.Ratio.Physical

/-!
# Growth across an inner crossing of the lower edge

When the upper edge stays positive, the position of a zero of the
lower edge gives a strict comparison of width growth and edge growth.
-/

namespace SPR.N9.Triple

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {x y : ℝ}

theorem middle_pos (hs : K.Stable) (odd u : Bool) {t : ℝ}
    (hl : root hs odd u 1 < t) (hr : t < root hs odd u 2) :
    0 < (edge K odd u).eval t := by
  have h₀ := (root_order hs odd u (by decide : (0 : Fin 4) < 1)).trans hl
  have h₃ := hr.trans (root_order hs odd u (by decide : (2 : Fin 4) < 3))
  rw [root_value hs,Fin.prod_univ_four,mul_assoc _ (t - root hs odd u 2)]
  exact mul_pos (edge_lead hs odd u) (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr hl))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr h₃)))

theorem rising (h : Reference K b) (odd : Bool) (hx : 0 < x) (hy : 0 < y)
    (h₁ : (edge K odd false).eval x < 0) (h₂ : 0 < (edge K odd false).eval y)
    (h₃ : 0 < (edge K odd true).eval x) :
    growth x y (width K odd) < growth x y (edge K odd true) := by
  have h₄ := h₂.trans (h.edge_lt odd hy)
  have hu : (width K odd).eval y < (edge K odd true).eval y := by
    rw [width,eval_sub]; linarith
  have hv : (edge K odd true).eval x < (width K odd).eval x := by
    rw [width,eval_sub]; linarith
  exact change_lt (width_pos h odd hx) (width_pos h odd hy) h₃ h₄
    ((mul_lt_mul_of_pos_right hu h₃).trans (mul_lt_mul_of_pos_left hv h₄))

theorem falling (h : Reference K b) (odd : Bool) (hx : 0 < x) (hy : 0 < y)
    (h₁ : 0 < (edge K odd false).eval x) (h₂ : (edge K odd false).eval y < 0)
    (h₃ : 0 < (edge K odd true).eval y) :
    growth x y (edge K odd true) < growth x y (width K odd) := by
  have h₄ := h₁.trans (h.edge_lt odd hx)
  have hu : (width K odd).eval x < (edge K odd true).eval x := by
    rw [width,eval_sub]; linarith
  have hv : (edge K odd true).eval y < (width K odd).eval y := by
    rw [width,eval_sub]; linarith
  exact change_lt h₄ h₃ (width_pos h odd hx) (width_pos h odd hy)
    ((mul_lt_mul_of_pos_right hv (width_pos h odd hx)).trans
      (mul_lt_mul_of_pos_left hu (width_pos h odd hy)))

end SPR.N9.Triple

