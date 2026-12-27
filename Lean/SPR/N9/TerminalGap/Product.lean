import Mathlib.Tactic

/-!
# A two-site product estimate with correlated losses

The loss on the earlier ordinate pays for the possible excess on the
later one. The ordering of the other two summands fixes the direction.
-/
namespace SPR.N9.TerminalGap
noncomputable section

theorem balance {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (hp : x * y ≤ d ^ 2) : x/(x+d) + y/(y+d) ≤ 1 := by
  rw [div_add_div _ _ (add_pos hx hd).ne' (add_pos hy hd).ne',
    div_le_iff₀ (mul_pos (add_pos hx hd) (add_pos hy hd))]
  linarith only [hp]

theorem ordered {x y d : ℝ} (hx : 0 < x) (h : x < y) (hd : 0 < d) :
    x/(x+d) < y/(y+d) := by
  rw [div_lt_div_iff₀ (add_pos hx hd) (add_pos (hx.trans h) hd)]
  linarith only [mul_pos hd (sub_pos.mpr h)]

theorem compare {u v z w a b : ℝ} (ho : u ≤ v) (hz : z ≤ w) (hs : u + v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (h₁ : a < 2 * u + 2 * z - 1) (h₂ : b < 2 * v + 2 * w - 1) :
    a*b < 4*(z*w) := by
  have he : 0 ≤ 1-2*u := by linarith only [ho,hs]
  have hf : b ≤ 2*w+(1-2*u) := by linarith only [hs,h₂]
  calc
    _ < (2*u+2*z-1)*(2*w+(1-2*u)) :=
      (mul_lt_mul_of_pos_right h₁ hb).trans_le (mul_le_mul_of_nonneg_left hf (ha.trans h₁).le)
    _ ≤ _ := by
      linarith only [sq_nonneg (1-2*u),mul_nonneg he (sub_nonneg.mpr hz)]

/-- The near and far endpoints are allowed to have different signs of slope. -/
theorem falling {x y d s A B : ℝ} (hx : 0 < x) (hxy : x < y)
    (hd : 0 < d) (hs : 0 < s) (hp : x * y ≤ d ^ 2) (ha : A < 0) (hb : B < 0)
    (hu : 1 / x - 2 / (x + d) - 2 / (x + s) < A)
    (hv : 1 / y - 2 / (y + d) - 2 / (y + s) < B) :
    A*B < 4 / ((x+s)*(y+s)) := by
  have hy := hx.trans hxy
  have cost {t L : ℝ} (ht : 0 < t) (h : 1/t - 2/(t+d) - 2/(t+s) < L) :
      -(t*L) < 2*(t/(t+d))+2*(t/(t+s))-1 := by
    have e := mul_lt_mul_of_pos_left h ht
    rw [mul_sub,mul_sub,mul_one_div,div_self ht.ne'] at e
    simp only [← mul_div_assoc] at e ⊢
    rw [mul_comm t (2:ℝ)] at e
    linarith only [e]
  have he := compare (ordered hx hxy hd).le (ordered hx hxy hs).le
    (balance hx hy hd hp) (neg_pos.mpr (mul_neg_of_pos_of_neg hx ha))
    (neg_pos.mpr (mul_neg_of_pos_of_neg hy hb)) (cost hx hu) (cost hy hv)
  rw [div_mul_div_comm,← mul_div_assoc,div_eq_mul_inv] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
  rw [div_eq_mul_inv]
  linarith only [he]

end
end SPR.N9.TerminalGap
