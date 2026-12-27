import SPR.N8.Shared44.Price

/-!
# A sharp truncation bound at the harmonic slope
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

private theorem truncate {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hh : t ≤ 1) :
    ((a + b) ^ 2 - (max 0 (b - a)) ^ 2) / 4 ≤ ((a + b * t) / 2) ^ 2 / t := by
  rw [le_div_iff₀ ht]
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (a-b*t)]
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hk := (mul_le_of_le_one_right (sq_nonneg b) hh).trans (pow_le_pow_left₀ hb h 2)
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk)]

variable (G : Geometry)

theorem harmonic :
    ratioZ G = (G.b + G.l₀ + (1 - G.b) * (1 / (1 + G.j))) / 2 := by
  have hy := G.yp
  have hj := G.jp
  have he := cap_pos hj hy
  unfold ratioZ Geometry.l₀ Geometry.J cap
  field_simp
  ring

theorem truncate_bound : G.D ≤ (1 + G.j) * ratioZ G ^ 2 := by
  have hp := add_pos zero_lt_one G.jp
  have h := truncate (a := G.b+G.l₀) (sub_nonneg.mpr G.b1.le)
    (one_div_pos.mpr hp) ((div_le_one hp).mpr (le_add_of_nonneg_right G.jp.le))
  rw [show G.b+G.l₀+(1-G.b) = 1+G.l₀ by ring,
    show 1-G.b-(G.b+G.l₀) = 1-2*G.b-G.l₀ by ring,← harmonic,
    div_div_eq_mul_div,div_one,mul_comm _ (1+G.j)] at h
  exact h

theorem lp : G.l₀ = (1 + G.b * G.y) / (1 + G.y) := by
  have hy := G.yp
  unfold Geometry.l₀ Geometry.J
  field_simp
  ring

theorem reserve :
    (1 + G.b * G.K) * (1 + G.b * G.N) ≤ (1 + G.K) * (1 + G.N) * G.l₀ := by
  have hh : 1+G.b*G.K ≤ (1+G.K)*G.l₀ := by
    rw [lp,← mul_div_assoc,le_div_iff₀ (add_pos zero_lt_one G.yp)]
    linarith only [mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr G.yK)]
  have hp := add_pos zero_lt_one (mul_pos G.bp G.Kp)
  rw [mul_right_comm (1+G.K)]
  exact mul_le_mul hh (add_le_add_right (mul_lt_of_lt_one_left G.Np G.b1).le _)
    (add_pos zero_lt_one (mul_pos G.bp G.Np)).le (hp.le.trans hh)

end
end SPR.N8.Shared44
