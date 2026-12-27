import SPR.N9.TwoPrices.Terminal

/-!
# A restriction using only the true axes and the pins v and y
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

theorem en_pos : 0 < envelope C C.N := by
  have hn : fall C C.y C.N < 0 := by
    apply neg_of_mul_pos_left _ (sub_neg.mpr C.vy).le
    rw [fall_eq C C.vy]
    exact sub_pos.mpr ((yp C).trans C.pN)
  exact mul_pos (mul_pos (mul_pos (C.Wpos _ C.zero_v) (mul_pos (gain_pos C (vN C))
    (growing C (πv C) (vN C)))) (sq_pos_of_ne_zero hn.ne))
    (limit_pos C (vN C) C.Nδ)

/-- Small-budget branch. Neither weak roots nor unobserved contacts occur in the test. -/
theorem true_end (hs : small C C.N) :
    (C.F true).eval C.v * (fall C C.n C.N * fall C C.γ C.N) *
      fall C C.δ C.N * norm C C.N < envelope C C.N := by
  have hf := Fv C
  have hd := falling C C.Nδ (vN C)
  rcases le_or_gt (norm C C.N) 0 with hn|hn
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (mul_pos hf (pair_pos C)) hd).le hn) (en_pos C)
  have h₁ : fall C C.h C.N < fall C C.n C.N :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (Hh C) (sub_pos.mpr (vN C))) _
  have hg : fall C C.γ C.N < 0 := by
    apply neg_of_mul_pos_left _ (sub_neg.mpr C.vγ).le
    rw [fall_eq C C.vγ]
    exact sub_pos.mpr (C.γn.trans (C.ny.trans ((yp C).trans C.pN)))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_neg_right h₁ hg) hf) hd) hn).trans
      (raw_end C hs)

end Band

end
end SPR.N9.TwoPrices
