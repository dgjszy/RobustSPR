import SPR.N9.Finish66.Exact

/-!
# Transport negativity by dividing by the square of the argument
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

def Good (G : Gaps) (a b : ℝ) :=
  (point G).Q a b ≤ 0 ∧ (point G).discount a b ≤ 0

/-- No positivity test for the leading coefficient is needed. -/
theorem decrease {r a b u v c : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : a < b*r)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (ht : u*r^2 < v*r+c) :
    (u*a-v*b)*a-c*b*b ≤ 0 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [mul_lt_mul_of_pos_right ht (sq_pos_of_pos ha),
    mul_le_mul_of_nonneg_left hb.le (mul_nonneg (mul_nonneg hv hr.le) ha.le),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb.le 2) hc]

include S

theorem transport {a b : ℝ} (ha : 0 < a) (hb : a < b*G.R) : Good G a b := by
  have hv := mul_nonneg (factor_pos S).le (linear_nonneg G)
  have hc := mul_nonneg (factor_pos S).le (constant_pos S).le
  rw [←second] at hv
  rw [←third S] at hc
  refine ⟨decrease G.Rp ha hb hv hc (raw_center S),?_⟩
  have hp : 0 < b := pos_of_mul_pos_left (ha.trans hb) G.Rp.le
  rw [Box.discount,P]
  norm_num [N]
  linarith only [mul_lt_mul_of_pos_left (Power66.discounted S) hp,
    mul_lt_mul_of_pos_left hb (add_pos_of_pos_of_nonneg one_pos (charge_nn (G := G)))]

end
end SPR.N9.Finish66
