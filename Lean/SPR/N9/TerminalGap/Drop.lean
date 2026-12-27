import SPR.N9.TerminalGap.Product

/-!
# The drop in a quadratic logarithmic derivative

Use the secant if it rises. For a falling secant the endpoints may
be negative. Then the two linear corrections to the secant have
opposite signs and their product gives a sharper estimate.
-/
namespace SPR.N9.TerminalGap
noncomputable section
variable {x y s d P Q A B k : ℝ}

theorem increasing {t : ℝ} (hx : 0 < x) (hxy : x < y) (hs : 0 < s)
    (hp : 0 < P) (hq : 0 < Q) (ht : 0 ≤ t)
    (he : Q = P + (y - x) * t) (hc : Q * (x + s) < P * (y + s)) :
    t/P - t/Q < (y-x) * (1 / ((x+s)*(y+s))) := by
  have hy := hx.trans hxy
  have h := sub_pos.mpr hxy
  have a : t/P < 1/(x+s) := by
    rw [div_lt_div_iff₀ hp (add_pos hx hs)]
    apply lt_of_mul_lt_mul_left _ h.le
    rw [he] at hc
    linarith only [hc]
  have b : t/Q < 1/(y+s) := by
    rw [div_lt_div_iff₀ hq (add_pos hy hs)]
    apply lt_of_mul_lt_mul_left _ h.le
    rw [he] at hc ⊢
    linarith only [hc]
  have ab := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a.le b
    (div_nonneg ht hq.le) (one_div_pos.mpr (add_pos hx hs))
  rw [div_mul_div_comm (1:ℝ) _ 1,one_mul] at ab
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left ab h)
  field_simp
  rw [he]
  ring

theorem decreasing (hp : 0 < P) (hq : 0 < Q) (hxy : x < y)
    (hk : 0 < k) (hb : B < 0)
    (he : Q = P + (y - x) * (P * A + (y - x) * k))
    (hf : P = Q - (y - x) * (Q * B - (y - x) * k)) :
    A - B < (y - x) * (A * B) := by
  have h := sub_pos.mpr hxy
  have hv : 0 < 2*Q - (y-x)*(Q*B) := sub_pos.mpr
    ((mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg hq hb)).trans (by positivity))
  have hs := neg_neg_of_pos (mul_pos (mul_pos h hk) hv)
  apply lt_of_mul_lt_mul_left _ (mul_pos hp hq).le
  have e : Q*B = P*A + 2*(y-x)*k := by
    apply mul_left_cancel₀ h.ne'
    linear_combination he + hf
  linear_combination Q*B * he - Q * e + hs

end
end SPR.N9.TerminalGap
