import SPR.N9.FourthPair.Slope

/-!
# Transport from the first weak even root through the last double zero
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

theorem end_cost : Q.f (-1) < (1 + G.j) * (1 + Q.ζ) * (1 - Q.μ) := by
  have ha := add_pos zero_lt_one Q.wp
  have hh := mul_lt_mul_of_pos_right (add_lt_add_right Q.wj (1:ℝ)) ha
  have hs := mul_lt_mul_of_pos_left (add_lt_add_right Q.wz (1:ℝ)) (add_pos zero_lt_one G.jp)
  have hz := mul_lt_mul_of_pos_right (hh.trans hs) (sub_pos.mpr Q.m1)
  simpa only [f,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg,pow_two] using hz

theorem end_bound : Q.f (-1) < (1 + G.j) * (1 + Q.ζ) * (1 + Q.o) := by
  exact Q.end_cost.trans (mul_lt_mul_of_pos_left (by linarith only [Q.mp,Q.op])
    (mul_pos (add_pos zero_lt_one G.jp) (add_pos zero_lt_one Q.zp)))

theorem at_node : (1 + G.b * Q.o) * Q.f (-1) <
    (1 + G.j) * (1 + Q.ζ) * (1 + Q.o) * Q.f (-G.b) := by
  have he : 1 - Q.μ ≤ Q.f (-G.b) := by
    have h := mul_lt_of_lt_one_left Q.mp G.b1
    have h₁ : 1 ≤ (1 + Q.ω * G.b) ^ 2 := one_le_pow₀
      (le_add_of_nonneg_right (mul_pos Q.wp G.bp).le)
    rw [f,mul_neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    rw [mul_comm Q.μ]
    exact (sub_le_sub_left h.le _).trans (le_mul_of_one_le_left
      (sub_pos.mpr (h.trans Q.m1)).le h₁)
  have hp := mul_pos (add_pos zero_lt_one G.jp) (add_pos zero_lt_one Q.zp)
  have hh := mul_le_mul_of_nonneg_left he hp.le
  refine (mul_lt_mul_of_pos_left (Q.end_cost.trans_le hh)
    (add_pos zero_lt_one (mul_pos G.bp Q.op))).trans_le ?_
  have ht := mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_lt_of_lt_one_left Q.op G.b1).le (1:ℝ))
    (mul_pos hp ((sub_pos.mpr Q.m1).trans_le he)).le
  convert ht using 1
  ring

variable (A : Q.Readings)
include A

theorem mass :
    ((1 + G.x) * (1 + G.y)) ^ 2 * ((1 - G.Δ) ^ 2 * Q.f (-1)) =
      G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N) * ((1 + Q.ζ) * (1 + Q.o)) := by
  have h := Q.root_eq A
  rw [root_read] at h
  simpa only [Z,tail,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg] using h

end Tail

end
end SPR.N9.FourthPair

