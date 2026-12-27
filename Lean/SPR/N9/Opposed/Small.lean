import SPR.N9.Opposed.Product

/-!
# A sum of nonnegative terms replaces the small rectangle
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


theorem pressure : h.L*h.D < h.n*h.b*h.Y :=
  (mul_lt_mul_of_pos_right h.small h.Dp).trans h.last

theorem small_sign :
    (1+h.b)*(h.X*h.D)^2 < h.n*h.b*(h.X-1)*(h.X^2-1) := by
  have hx := mul_pos h.Xp (add_pos one_pos h.bp)
  have hu := mul_lt_mul_of_pos_right h.threshold hx
  rw [add_mul,div_mul_cancel₀ _ hx.ne'] at hu
  have he : (1+h.n)*(1+h.b) = h.X := rfl
  have hp : h.X*h.D*(1+h.b) < h.L*(h.X^2-1) := by
    linarith only [hu,congrArg (fun t : ℝ ↦ t*h.L*h.X) he]
  have hr := mul_lt_mul_of_pos_right h.pressure h.Xp
  have hn : h.X^2 > 1 := one_lt_pow₀ h.large (by decide)
  apply (show (1+h.b)*(h.X*h.D)^2 < h.L*(h.X^2-1)*(h.X*h.D) by
    linarith only [mul_lt_mul_of_pos_right hp (mul_pos h.Xp h.Dp)]).trans
  rw [←h.XY]
  linarith only [mul_lt_mul_of_pos_right hr (sub_pos.mpr hn)]

private theorem small_sum {b n : ℝ} (hb : 0 < b) (hn : b < n) (ht : n ≤ 1) :
    n*b*((1+n)*(1+b)-1)*(((1+n)*(1+b))^2-1) ≤
      (1+b)*(n^2*(1+b)+b^2*(1+n)+n*b)^2 := by
  have hp := hb.trans hn
  have hf := sub_pos.mpr hn
  have hl := sub_nonneg.mpr ht
  have hr : 0 ≤ 2-n^2-n^3 := by
    linarith only [pow_le_one₀ hp.le ht (n := 2),pow_le_one₀ hp.le ht (n := 3)]
  have hi : 0 ≤ n^4-n^2*b^2 := by
    rw [show n^4-n^2*b^2 = n^2*(n-b)*(n+b) by ring]
    positivity
  rw [←sub_nonneg]
  rw [show (1+b)*(n^2*(1+b)+b^2*(1+n)+n*b)^2 - n*b*((1+n)*(1+b)-1)*(((1+n)*(1+b))^2-1) =
      (n^4-n^2*b^2)+b^4+b*(3*b^4+5*b^2*(n-b)^2+7*b*(n-b)^3+2*(n-b)^4)+
      b^4*n*(2-n^2-n^3)+n^2*b^5+2*n^3*b^3*(1-n)+2*(1-n)*b^3*(n-b)*(2*n+b)
      by ring]
  positivity

theorem high : 1 < h.n := by
  by_contra! ht
  have hh := h.small_sign
  rw [h.XD,X] at hh
  exact hh.not_ge (small_sum h.bp h.bn ht)

end Window

end
end SPR.N9.Opposed

