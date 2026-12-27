import SPR.N9.Low66.Threshold

/-!
# Two sharpened endpoint tests for the low branch
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

theorem left {s : ℝ} (hp : 0 < s) (hs : s < 7/40) : Test s (1+3*s) (13/5) 0 := by
  refine ⟨by positivity,by norm_num,le_rfl,by linarith only [hs],
    by linarith only [hp],?_,?_⟩
  · field_simp
    linarith only [mul_lt_mul_of_pos_right hs hp,hp]
  · field_simp
    linarith only [hs,hp,sq_nonneg s]

theorem right {s : ℝ} (hp : 0 < s) (hs : s < 7/40) :
    Test s (1+4*s/(1-s)^2) (21/10) 0 := by
  have hu : s < 1 := by linarith only [hs]
  have hh : 3*s ≤ 4*s/(1-s)^2 := by
    rw [le_div_iff₀ (pow_pos (sub_pos.mpr hu) 2)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀
      (sub_nonneg.mpr hu.le) (by linarith only [hp]) (n := 2)) hp.le,hp]
  refine ⟨by linarith only [hh,hp],by norm_num,le_rfl,by linarith only [hs],
    by linarith only [hh,hp],?_,?_⟩
  · exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (add_le_add_right hh _) (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hs]))
        (by positivity))) _) (left hp hs).low
  have hv := sub_pos.mpr hu
  field_simp
  linarith only [hs,hp,sq_nonneg (8*s-1),sq_nonneg s,pow_pos hp 3,mul_lt_mul_of_pos_right hs hp,
    mul_lt_mul_of_pos_right hs (sq_pos_of_pos hp)]

end
end SPR.N9.Low66
