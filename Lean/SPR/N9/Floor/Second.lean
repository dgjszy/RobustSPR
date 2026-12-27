import SPR.N9.Floor.Data

/-!
# Transport the second bound to the upper endpoint by two simple fractions
-/
namespace SPR.N9.Floor.Data
noncomputable section
variable (P : Data)

theorem cap {t : ℝ} (ht : 1 < t) : P.W t < 1 :=
  sub_lt_self _ (div_pos (mul_pos (mul_pos P.rp P.hp) (sub_pos.mpr ht)) (P.bp ht))

theorem Wpos {t : ℝ} (ht : 1 < t) : 0 < P.W t := by
  have he := mul_lt_of_lt_one_right P.rp P.h1
  rw [W,sub_pos,div_lt_iff₀ (P.bp ht)]
  unfold base
  linarith only [sq_nonneg P.r,mul_lt_mul_of_pos_right
    (he.trans (show P.r < 1 from sub_lt_self _ P.hp)) (sub_pos.mpr ht)]

theorem decompose {t : ℝ} (ht : 1 < t) :
    (1 - P.X / t) * P.W t = 1 - P.r * P.h -
      (P.X / (1 + P.r)) / t -
      (P.r^3 * P.base P.X / (1 + P.r)) / P.base t := by
  have ha := add_pos one_pos P.rp
  have hb := P.bp ht
  have hp := one_pos.trans ht
  unfold W
  field_simp
  unfold base r
  ring

theorem mono : (1 - P.X / P.b) * P.W P.b ≤ (1 - P.X / P.E) * P.W P.E := by
  rw [P.decompose P.b1,P.decompose P.E1]
  have ha := add_pos one_pos P.rp
  exact sub_le_sub
    (sub_le_sub_left (div_le_div_of_nonneg_left (div_pos P.Xp ha).le
      (one_pos.trans P.b1) P.bE.le) _)
    (div_le_div_of_nonneg_left (div_pos (mul_pos (pow_pos P.rp 3) (P.bp P.X1)) ha).le
      (P.bp P.b1) (add_le_add_left (sub_le_sub_right P.bE.le _) _))

theorem upper : P.C - P.X < (1 - P.X / P.E) * P.W P.E := by
  refine lt_of_lt_of_le ?_ P.mono
  have hb := P.bp P.b1
  have hp := one_pos.trans P.b1
  unfold W
  field_simp
  unfold base r
  linarith only [P.second]

end
end SPR.N9.Floor.Data
