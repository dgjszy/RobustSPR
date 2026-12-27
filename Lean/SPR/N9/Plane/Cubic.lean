import SPR.N9.Plane.Ends

/-!
# The explicit lower bounds for the fourth price
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def factor3 := P.pi P.p / P.pi P.q * ((1 + P.μ * P.q) / (1 + P.μ * P.p)) ^ 3

theorem scalar {x : ℝ} (hx : 0 < x) : 0 < 1 + P.μ * x :=
  add_pos one_pos (mul_pos P.mp hx)
theorem large : 1 < (1 + P.μ * P.q) / (1 + P.μ * P.p) :=
  (one_lt_div (P.scalar P.pp)).mpr (add_lt_add_right (mul_lt_mul_of_pos_left P.pq P.mp) _)

theorem bound3 : P.factor3 ≤ P.ω := by
  apply le_trans _ P.cubic
  rw [P.product P.qp,P.product P.pp,factor3]
  have h (x : ℝ) : 1 + P.μ * x = P.μ * (P.κ + x) := by
    rw [mul_add,κ,mul_one_div_cancel P.mp.ne']
  rw [h P.q,h P.p,mul_div_mul_left _ _ P.mp.ne']
  rw [div_div_div_comm,div_pow,div_eq_mul_inv (_ / _) (P.pi P.q / P.pi P.p),
    inv_div,mul_comm]

theorem lower3 : P.pi P.p / P.pi P.q ≤ P.ω :=
  le_trans (le_mul_of_one_le_right (div_pos (P.pip P.pp) (P.pip P.qp)).le
    (one_le_pow₀ P.large.le)) P.bound3

theorem crude : (P.p / P.q) ^ 3 ≤ P.ω := by
  apply le_trans _ P.lower3
  have h (i : ℝ) (hi : 0 < i) : P.p / P.q ≤ (P.p + i) / (P.q + i) := by
    rw [div_le_div_iff₀ P.qp (add_pos P.qp hi)]
    linarith only [mul_pos hi (sub_pos.mpr P.pq)]
  have hp := div_pos P.pp P.qp
  rw [pi,pi,← div_mul_div_comm,← div_mul_div_comm,pow_succ,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h P.b P.bp) hp.le) (h P.h P.hp) hp.le
    (mul_pos hp (div_pos (add_pos P.pp P.bp) (add_pos P.qp P.bp))).le

theorem qlower {w : ℝ} (hw : 0 ≤ w) (hu : w < 1) : P.q ≤ P.limit w := by
  rw [limit,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hu)]
  exact mul_le_of_le_one_right (sub_pos.mpr P.pq).le (sub_le_self _ hw)

end Data

end
end SPR.N9.Plane
