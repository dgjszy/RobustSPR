import SPR.N9.Room115.Physical

/-!
# A sharp universal cost for the moving low pair
-/
namespace SPR.N9.Ratio115
noncomputable section

open SPR.N8

/-- Keep the displacement in the constant. It is enough to take the
square of the quadratic left over after the first comparison. -/
theorem sharp {w v : ℝ} (hw : 0 < w) (hv : w < v) :
    Real.sqrt 3 / 2 ≤ (v^2-v*w+w^2)/((v-w)*(v+w)) := by
  have hp := hw.trans hv
  have hu := mul_pos (sub_pos.mpr hv) (add_pos hp hw)
  rw [le_div_iff₀ hu]
  have hd : 0 ≤ v^2-v*w+w^2 := by
    linarith only [mul_pos hp (sub_pos.mpr hv),sq_nonneg w]
  apply le_of_sq_le_sq _ hd
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [sq_nonneg (v^2-4*v*w+w^2)]

theorem cost {w v i u b : ℝ} (hw : 0 < w) (hv : w < v)
    (hi : 0 < i) (hu : i < u) (hv' : u < v) (hb : 0 < b)
    (ha : w*w < b*(v-w)) :
    Real.sqrt 3 / 2 * i * ((v+w)/v) < u+b := by
  have hp := hu.trans hv'
  have hd := hi.trans hp
  have hg := sub_pos.mpr hv
  have hh := add_pos hd hw
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sharp hw hv) hi.le)
    (div_pos hh hd).le
  apply he.trans_lt
  field_simp
  linarith only [mul_lt_mul_of_pos_left ha hi,mul_pos
    (mul_pos hd hg) (sub_pos.mpr hu),mul_pos (mul_pos hb hg) (sub_pos.mpr hp)]

end
end SPR.N9.Ratio115
