import SPR.N9.HighBill.Affine

/-!
# The shift improves the derivative and the secant simultaneously
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair

namespace Table
variable (P : Frame)

def rate (two : Bool) := if two then P.k₁ else P.k₀
def start (two : Bool) := if two then P.j₁ else P.j₀

theorem slope (two : Bool) : high P two ≤ 1 / P.U + rate P two := by
  have hu := P.Up
  have hv := P.Vp
  have hq := P.qp
  have hi : 1 / P.V ≤ 1 / (P.q - P.m) :=
    one_div_le_one_div_of_le (sub_pos.mpr (P.mp.trans P.lt))
      (show P.q - P.m ≤ P.V by unfold Frame.V; linarith only [P.im])
  have hh : high P two = 1 / P.U + (1 / P.q + 1 / P.V +
      if two then 1 / P.V else 0) := by
    cases two <;> simp only [high,base,Bool.false_eq_true,if_false,if_true]
    all_goals field_simp
    all_goals ring
  rw [hh]
  cases two <;> simp only [rate,Frame.k₁,Frame.k₀,Bool.false_eq_true,if_false,if_true] <;>
    linarith only [hi]

def origin := 1 / P.p + P.q / P.p * (1 / v P)

theorem moved : origin P ≤ P.j₀ := by
  have hi : 1 / v P ≤ 1 / (P.p - P.m) :=
    one_div_le_one_div_of_le (sub_pos.mpr P.mp)
      (show P.p - P.m ≤ v P by unfold v; linarith only [P.im])
  exact add_le_add_right (mul_le_mul_of_nonneg_left hi (div_pos P.qp P.pp).le) _

theorem rising (two : Bool) : early P two ≤ 1 / u P + P.U / u P * start P two := by
  have hu := up P
  have hv := vp P
  have hp := P.pp
  have hq := P.qp
  have hn := P.pos
  have ht := moved P
  have hx : early P two = 1 / u P + P.U / u P *
      (if two then origin P + (1 + P.gap * origin P) * (1 / v P) else origin P) := by
    cases two <;> simp only [early,sec,side,origin,Bool.false_eq_true,if_false,if_true]
    all_goals field_simp
    all_goals simp only [Span.gap,v,Frame.V]
    all_goals ring
  rw [hx]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (div_pos P.Up hu).le
  cases two
  · exact ht
  exact add_le_add ht (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left ht hn.le) _) (one_div_pos.mpr hv).le)

end Table

end
end SPR.N9.HighBill
