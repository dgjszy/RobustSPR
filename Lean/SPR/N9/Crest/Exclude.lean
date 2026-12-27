import SPR.N9.Crest.Contacts

/-!
# Positive displacement and gain below one from a single descending pair
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

theorem left_pos (hb : P.b ≤ 1 / 2) : 0 ≤ P.lowZ false :=
  div_nonneg (mul_nonneg P.pp.le (first P.pp P.pq P.bp hb))
    (mul_pos (P.dp false) (P.Fp false)).le

theorem right_pos (hb : 1 / 2 ≤ P.b) : 0 ≤ P.lowZ true :=
  div_nonneg (mul_nonneg P.pp.le (second P.pp P.pq hb P.b1))
    (mul_pos (P.dp true) (P.Fp true)).le

namespace Tests
variable {P} (g : P.Tests)
include g

/-- A clamped zero cannot survive either b interval. -/
theorem positive : 0 < P.z := by
  rcases le_total P.b (1 / 2) with h|h
  · exact (P.left_pos h).trans_lt (g.low false)
  exact (P.right_pos h).trans_lt (g.low true)

theorem gap (t : Bool) : P.c - P.z < P.lowC t - P.lowZ t := by
  apply lt_of_mul_lt_mul_right _ (add_pos P.qp (P.Lp t)).le
  linarith only [g.upper t,P.intercept_c t,
    mul_pos (sub_pos.mpr (g.low t)) (add_pos P.pp (P.Lp t))]

/-- Equation (1696) forces the small-gain branch, even at unit gain. -/
theorem gain : P.Y < 1 := by
  by_contra! hy
  have he : P.b ≤ 1 / 2 := by
    have ht := P.large_b hy
    rw [P.ss] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hy P.bp.le,P.high]
  have hp := P.left_pos he
  have hz := g.low false
  have hx := g.gap false
  have hc := sub_pos.mp ((sub_pos.mpr g.zc).trans hx)
  have h₁ : (P.c - P.z) * (P.lowC false + 1 / 2) ≤
      (P.lowC false - P.lowZ false) * (P.c + 1 / 2) := by
    linarith only [mul_pos (sub_pos.mpr hx) (show 0 < P.z + 1 / 2 by linarith only [P.zz]),
      mul_pos (sub_pos.mpr g.zc) (sub_pos.mpr hz)]
  have h₂ := mul_lt_mul_of_pos_right (P.large_half hy)
    (show 0 < P.lowC false + 1 / 2 by linarith only [hp,hc])
  have h₃ := mul_le_mul_of_nonneg_right (P.low_triangle he)
    (show 0 ≤ P.c + 1 / 2 by linarith only [P.cp])
  linarith only [h₁,h₂,h₃,mul_pos (mul_pos (sub_pos.mpr hz)
    (show 0 < P.c + 1 / 2 by linarith only [P.cp]))
    (show 0 < P.lowC false + 1 / 2 by linarith only [hp,hc])]
end Tests

end Source
end
end SPR.N9.Crest
