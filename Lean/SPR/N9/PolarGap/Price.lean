import SPR.N9.PolarGap.Jet

/-!
# A third derivative sign from the geometric mean of the gaps

The third derivative has a strictly positive residual at equality
because the late sites are distinct.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Jet

def cost (j p q : ℝ) : Jet := (fall j).times ((double p).times (double q))

theorem cost_at {j p q t : ℝ} (ht : t < p) (hu : t < q) : (cost j p q).At t :=
  (fall_at _ _).times ((double_at ht).times (double_at hu))

def two (x y : ℝ) := 3*x^2+4*x*y+3*y^2
def three (x y : ℝ) := 4*x^3+6*x^2*y+6*x*y^2+4*y^3

theorem coefficients {x y D : ℝ} (hy : 0 < y) (hx : y < x)
    (hd : 0 < D) (h : 1 ≤ D * (x + y)) :
    0 < 2*D * (x + y)-1 ∧ 0 < D*two x y-2*(x+y) ∧ 0 < D*three x y-two x y := by
  have hp := hy.trans hx
  have s : 0 < two x y := by unfold two; positivity
  have a := mul_le_mul_of_nonneg_right h (add_pos hp hy).le
  have b := mul_le_mul_of_nonneg_right h s.le
  have c := mul_pos hd (mul_pos (add_pos hp hy) (sq_pos_of_pos (sub_pos.mpr hx)))
  have e := mul_pos hd (add_pos (sq_pos_of_pos hp) (sq_pos_of_pos hy))
  unfold two three at *
  exact ⟨by linarith only [h],by linarith only [a,e],by linarith only [b,c]⟩

theorem cost_positive {p q j t : ℝ} (ht : t < j) (hj : j < p) (hp : p < q)
    (h : 1 ≤ (j - t) * (inv p t + inv q t)) : (cost j p q).Positive t := by
  have h₁ := sub_pos.mpr (ht.trans hj)
  have h₂ := sub_pos.mpr (ht.trans (hj.trans hp))
  have d := sub_pos.mpr ht
  have x : 0 < inv p t := one_div_pos.mpr h₁
  have y : 0 < inv q t := one_div_pos.mpr h₂
  have z : inv q t < inv p t := one_div_lt_one_div_of_lt h₁ (sub_lt_sub_right hp _)
  obtain ⟨a,b,c⟩ := coefficients y z d h
  have H : 0 < inv p t ^ 2 * inv q t ^ 2 := by positivity
  have hd := mul_pos H a
  have he := mul_pos H b
  have hk := mul_pos H c
  simp only [Positive,cost,times,fall,double]
  unfold two at he
  unfold three two at hk
  exact ⟨by positivity,by linarith only [hd],by linarith only [he],by linarith only [hk]⟩

theorem short {p q j m t : ℝ} (ht : t ≤ m) (hm : m < j) (hj : j < p) (hp : p < q)
    (h : (p - j) * (q - j) ≤ (j - m) ^ 2) : (cost j p q).Positive t := by
  apply cost_positive (ht.trans_lt hm) hj hp
  have h₁ := sub_pos.mpr ((ht.trans_lt hm).trans hj)
  have h₂ := sub_pos.mpr ((ht.trans_lt hm).trans (hj.trans hp))
  have u := pow_le_pow_left₀ (sub_pos.mpr hm).le (sub_le_sub_left ht j) 2
  unfold inv
  field_simp
  linarith only [h,u]

end
end SPR.N9.PolarGap
