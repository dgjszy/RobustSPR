import SPR.N9.FourthPair.Data

/-!
# The late factors separate in the entire odd window
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

theorem f_upper {t : ℝ} (hp : 0 < t) (hz : Q.ζ * t < 1) : Q.f t ≤ 1 + t / G.s := by
  have hw := (mul_lt_mul_of_pos_right Q.wz hp).trans hz
  have he : 1 - Q.ω * t ≤ 1 := sub_le_self _ (mul_pos Q.wp hp).le
  have hh := pow_le_pow_left₀ (sub_pos.mpr hw).le he 2
  rw [one_pow] at hh
  apply le_trans (mul_le_of_le_one_left (add_pos zero_lt_one (mul_pos Q.mp hp)).le hh)
  rw [← one_div_mul_eq_div]
  exact add_le_add_right (mul_le_mul_of_nonneg_right Q.ms.le hp.le) _

theorem interior (A : Q.Readings) {t : ℝ} (ht : 0 < t) (hd : G.d * t < 1) :
    G.θ * (1 + t / G.c) * (1 - G.d * t) < (1 + t) ^ 2 * (1 - G.x * t) ^ 2 := by
  have hx := (mul_lt_mul_of_pos_right G.xd ht).trans hd
  have hy := (mul_lt_mul_of_pos_right G.yx ht).trans hx
  have hj := mul_lt_mul_of_pos_right (jp G) ht
  have hz := mul_lt_mul_of_pos_right (Q.zj.trans (jp G)) ht
  have he := mul_pos (add_pos zero_lt_one (div_pos ht G.sp))
    (mul_pos (sub_pos.mpr (hj.trans hy)) (sub_pos.mpr (hz.trans hy)))
  apply lt_of_mul_lt_mul_right _ he.le
  refine lt_of_eq_of_lt (b := G.θ * od G t * (1 - Q.ζ * t)) (by unfold od; ring) ?_
  apply (A.window t ht hd).trans_le
  have hf := Q.f_upper ht (hz.trans hy)
  have hg : 0 ≤ Q.f t := mul_nonneg (sq_nonneg _) (add_pos zero_lt_one (mul_pos Q.mp ht)).le
  have hk := mul_le_mul (sub_le_sub_left hj.le 1) (sub_le_sub_left hz.le 1)
    (sub_pos.mpr hy).le (sub_pos.mpr (hj.trans hy)).le
  rw [← pow_two] at hk
  have ha := pow_le_pow_left₀ (add_pos zero_lt_one (mul_pos G.Δp ht)).le
    (add_le_add_right (mul_lt_of_lt_one_left ht G.D1).le _) 2
  have hu := mul_le_mul ha hf hg (sq_nonneg _)
  have hv := mul_le_mul hk hu (mul_nonneg (sq_nonneg _) hg)
    (mul_pos (sub_pos.mpr (hj.trans hy)) (sub_pos.mpr (hz.trans hy))).le
  unfold Z
  convert mul_le_mul_of_nonneg_left hv (sq_nonneg (1 - G.x * t)) using 1 <;> ring

end Tail

end
end SPR.N9.FourthPair

