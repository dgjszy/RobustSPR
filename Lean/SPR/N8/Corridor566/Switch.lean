import SPR.N8.Corridor566.Odd
import SPR.N8.Corridor566.Ratios

/-!
# The values of the upper spectrum on the early side of the switch
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene

variable (D : Scene)

def up (t : ℝ) := (D.s-t)/(1-t)
def down (t : ℝ) := (t-D.s)/(t-1)
def product (t : ℝ) := D.T t * D.h₀ t

theorem up_pos {t : ℝ} (ht : t < 1) : 0 < D.up t :=
  div_pos (sub_pos.mpr (ht.trans D.ws)) (sub_pos.mpr ht)

theorem down_pos {t : ℝ} (ht : D.s < t) : 0 < D.down t :=
  div_pos (sub_pos.mpr ht) (sub_pos.mpr (D.ws.trans ht))

theorem down_inc {t v : ℝ} (ht : D.s < t) (hv : t < v) : D.down t < D.down v := by
  rw [down, down, div_lt_div_iff₀ (sub_pos.mpr (D.ws.trans ht))
    (sub_pos.mpr (D.ws.trans (ht.trans hv)))]
  linarith only [mul_pos (sub_pos.mpr D.ws) (sub_pos.mpr hv)]

theorem product_eq (t : ℝ) :
    D.product t = D.g*(D.τ+t)*(t-D.c)*(t-D.η)*(D.d-t)*(D.k-t)*(D.j-t)*(D.n-t) := by
  rw [product, T, h₀, show D.c-t = -(t-D.c) by ring, show D.η-t = -(t-D.η) by ring]
  simp only [mul_neg, neg_neg, mul_assoc, mul_comm, mul_left_comm]

theorem start_price : 0 < D.product 1 := by
  rw [D.product_eq]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (mul_pos D.gp (add_pos D.τp zero_lt_one)) (sub_pos.mpr D.cw))
    (sub_pos.mpr D.ηw)) (sub_pos.mpr D.wd)) (sub_pos.mpr D.wk))
    (sub_pos.mpr D.wj)) (sub_pos.mpr D.wn)

namespace Valid

variable {D : Scene} (V : D.Valid)
include V

theorem paid : D.product 1 < D.P 1 := by
  have ht : D.T 1 < 0 := mul_neg_of_pos_of_neg (add_pos D.τp zero_lt_one)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr D.cw)
      (sub_pos.mpr D.wd)) (sub_pos.mpr D.wj))
  have he := V.switch
  unfold K gap at he
  unfold product
  linarith only [he, mul_neg_of_neg_of_pos ht (at_one D)]

theorem saved : D.P D.s = D.product D.s := by
  rw [V.identity, show D.X D.s = 0 by simp [X], zero_mul, zero_add, product]

end Valid
end Scene

end
end SPR.N8.Corridor566
