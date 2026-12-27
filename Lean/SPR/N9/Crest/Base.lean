import SPR.N9.Crest.Ordered

/-!
# A bound using only the descending angle and root order
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

theorem drop_poles :
    (1 - P.h) * (1 - P.a / P.h) * P.b < (1 - P.b) * (1 - P.a / P.b) * P.h := by
  have h₁ := fee_pos P.kp P.k1 (le_refl 1) P.ap P.ab P.b1
  have h₂ := fee_pos P.kp P.k1 P.m1.le P.ap P.ab P.b1
  have h₃ := fee_pos P.kp P.k1 (le_refl 1) P.ap P.ah P.h1
  have ht := raise P.ap P.ab P.bh P.h1 P.kp P.k1 P.mp (m := 1)
    (by simpa using P.m1.le) (by norm_num)
  rw [one_pow] at ht
  have hd := cross_down h₂ h₁
    (mul_pos (add_pos P.cp P.hp) (add_pos_of_nonneg_of_pos P.zz P.bp)) P.down ht
  have he : fee P.a P.k 1 P.h * P.b < fee P.a P.k 1 P.b * P.h := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (add_pos P.cp P.bp)
      (add_pos_of_nonneg_of_pos P.zz P.hp)).le
    linarith only [mul_lt_mul_of_pos_left hd P.hp,
      mul_pos (mul_pos h₃ (sub_pos.mpr P.bh)) (mul_pos P.hp (add_pos_of_nonneg_of_pos P.zz P.bp)),
      mul_nonneg (mul_pos (mul_pos h₃ (add_pos P.cp P.bp)) (sub_pos.mpr P.bh)).le P.zz]
  have hp := mul_pos (mul_pos (sub_pos.mpr P.h1)
    (sub_pos.mpr ((div_lt_one P.hp).mpr P.ah))) P.bp
  have hn := unit_mul P.bp P.b1 P.k1.le
  have hm := unit_mul P.hp P.h1 P.k1.le
  simp only [fee,mul_one,one_mul] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_lt_div_iff₀ hm hn] at he
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [he,mul_pos hp (mul_pos P.kp (sub_pos.mpr P.bh))]

theorem weak_cap : P.a * (P.b + P.h - P.b * P.h) < P.b * P.h := by
  have he := P.drop_poles
  rw [one_sub_div P.hp.ne',one_sub_div P.bp.ne',← mul_div_assoc,← mul_div_assoc,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ P.hp P.bp] at he
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr P.bh).le
  linarith only [he]

end Source
end
end SPR.N9.Crest
