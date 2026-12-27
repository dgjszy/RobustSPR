import SPR.N9.Crest.Ordered

/-!
# Derive the gain square margin without differentiating
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

theorem large (hy : 1 ≤ P.Y) :
    P.s ^ 2 * (P.c + P.h) * (P.z + P.b) < (1 - P.h) * (P.c - P.z) := by
  have hs : 1 ≤ P.s := (Real.le_sqrt (by norm_num) P.Yp.le).mpr (by simpa using hy)
  have ht := P.angular zero_lt_one le_rfl (by simpa using P.m1.le)
  rw [one_pow,one_mul] at ht
  have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (large_curve hs P.high P.h1 P.bh P.hs2)
      (add_pos P.cp P.hp).le) (add_pos_of_nonneg_of_pos P.zz P.bp).le) ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr P.h1)] at h
  rwa [mul_comm (1 - P.h)]

theorem large_b (hy : 1 ≤ P.Y) : P.b * P.s ^ 2 < 1 - P.h := by
  apply lt_of_mul_lt_mul_left _ P.cp.le
  linarith only [P.large hy,mul_nonneg (sub_pos.mpr P.h1).le P.zz,
    mul_nonneg (mul_nonneg (sq_nonneg P.s) (add_pos P.cp P.hp).le) P.zz,
    mul_nonneg (mul_nonneg (sq_nonneg P.s) P.hp.le) P.bp.le]

theorem square : P.k * P.a < P.h ^ 2 := by
  rw [← P.rel]
  have ht : P.b * P.s ^ 2 < P.h := by
    rcases le_total P.Y 1 with hy|hy
    · rw [P.ss]
      exact (mul_le_of_le_one_right P.bp.le hy).trans_lt P.bh
    linarith only [P.large_b hy,P.high]
  linarith only [mul_lt_mul_of_pos_left ht P.hp]

theorem large_half (hy : 1 ≤ P.Y) :
    2 * (P.z + P.b) * (P.c + 1 / 2) < P.c - P.z := by
  have hs : 1 ≤ P.s ^ 2 := hy.trans P.ss.ge
  have ht := P.large hy
  have h₀ := mul_pos (add_pos P.cp P.hp) (add_pos_of_nonneg_of_pos P.zz P.bp)
  have h₁ := mul_le_mul_of_nonneg_right hs h₀.le
  have hc : P.z < P.c := sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos (mul_pos (pow_pos P.sp 2) (add_pos P.cp P.hp))
      (add_pos_of_nonneg_of_pos P.zz P.bp)).trans ht) (sub_pos.mpr P.h1).le)
  linarith only [ht,h₁,mul_pos (sub_pos.mpr P.high) (sub_pos.mpr hc),
    mul_pos (sub_pos.mpr P.high) (add_pos_of_nonneg_of_pos P.zz P.bp)]

end Source
end
end SPR.N9.Crest
