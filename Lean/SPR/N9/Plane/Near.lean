import SPR.N9.Plane.Budget

/-!
# The near prices at the actual u and v
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

theorem u_low : (P.p - P.z) / P.p < (P.u - P.z) / P.u := by
  rw [div_lt_div_iff₀ P.pp P.up]
  linarith only [mul_pos P.zp (sub_pos.mpr P.pu)]

theorem u_high : (P.q - P.p) / (P.c - P.p) < (P.q - P.u) / (P.c - P.u) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr P.pc) (sub_pos.mpr P.uc)]
  linarith only [mul_pos (sub_pos.mpr P.cq) (sub_pos.mpr P.pu)]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem near : P.G * (P.q - P.p) * (1 - P.z / P.p) < (P.c - P.p) * P.M P.u := by
  have h := mul_lt_mul_of_pos_right
    (mul_lt_mul P.u_low P.u_high.le (div_pos (sub_pos.mpr P.pq) (sub_pos.mpr P.pc))
      (div_pos (sub_pos.mpr P.zu) P.up).le) P.Gp
  have hk : (P.u - P.z) / P.u * ((P.q - P.u) / (P.c - P.u)) * P.G < P.M P.u := by
    rw [div_mul_div_comm,div_mul_eq_mul_div,
      div_lt_iff₀ (mul_pos P.up (sub_pos.mpr P.uc)),mul_comm (P.M P.u)]
    exact g.u
  have he := h.trans hk
  rw [← one_sub_div P.pp.ne',← mul_div_assoc,div_mul_eq_mul_div,
    div_lt_iff₀ (sub_pos.mpr P.pc)] at he
  linarith only [he]

theorem ka : P.k * P.a < P.h ^ 2 := by
  rw [sq]
  exact ((mul_lt_of_lt_one_left P.ap P.k1).trans g.small).trans
    (mul_lt_mul_of_pos_right P.bh P.hp)

theorem allowance {y : ℝ} (hy : 0 < y) : P.M y < 1 + P.ell / (y + P.h) := by
  have h := add_pos hy P.hp
  rw [M]
  field_simp
  linarith only [g.ka,mul_le_mul_of_nonneg_right
    (show 1 - 2 * P.h + P.k * P.a ≤ P.ell from le_max_right _ _) hy.le,
    mul_nonneg P.ell0 P.hp.le]

theorem below : P.M P.u * P.Γ < 1 := by
  have he := (g.allowance P.up).trans_le (add_le_add_right
    (div_le_div_of_nonneg_left P.ell0 (add_pos P.pp P.hp)
      (add_le_add_left P.pu.le P.h)) 1)
  rw [Γ,← mul_div_assoc, div_lt_one (add_pos_of_pos_of_nonneg (add_pos P.pp P.hp) P.ell0)]
  have ht := mul_lt_mul_of_pos_right he (add_pos P.pp P.hp)
  rwa [add_mul,one_mul,div_mul_cancel₀ _ (add_pos P.pp P.hp).ne'] at ht

theorem above : (P.v + P.b) * P.M P.v < P.v + P.L := by
  have he := (g.allowance P.vp).trans_le (add_le_add_right
    (div_le_div_of_nonneg_left P.ell0 (add_pos P.vp P.bp)
      (add_le_add_right P.bh.le P.v)) 1)
  have ht := mul_lt_mul_of_pos_left he (add_pos P.vp P.bp)
  rw [mul_add,mul_one,mul_div_cancel₀ _ (add_pos P.vp P.bp).ne',add_assoc] at ht
  exact ht
end Tests
end Data

end
end SPR.N9.Plane
