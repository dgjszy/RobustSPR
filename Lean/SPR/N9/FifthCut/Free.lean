import SPR.N9.FifthCut.Outer

/-!
# Both terminal orientations admit the earlier-root test without a branch assumption
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8
variable {D : Frame} (F : D.Fifth)

theorem free_limit {q : ℝ} (h : D.FirstPart) (hq : D.γ < q)
    (hs : D.s < F.u) (hx : F.ξ < D.s) (ht : D.window*F.test q < 1) :
    D.window*F.innerTest < 1 := by
  obtain ⟨hp,he⟩ := F.outer_lower hs hx
  obtain ⟨ha,hb⟩ := outer_cost h hq
  have hd : (F.u-D.i)/(D.i-D.τ) < F.separation :=
    div_lt_div_of_pos_right (sub_lt_sub_right F.uv _) (sub_pos.mpr D.τi)
  have hh := mul_lt_mul (mul_lt_mul_of_pos_left he
    (show (0:ℝ) < Real.sqrt 3 / 2 by positivity)) hd.le
    (div_pos (sub_pos.mpr F.iu) (sub_pos.mpr D.τi)) F.size_pos.le
  have hr := mul_lt_mul hh hb.le ha (mul_pos F.size_pos F.sep_pos).le
  have hm := add_lt_add_of_lt_of_le hb
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.le) (by norm_num : (0:ℝ) ≤ 2))
  exact (mul_lt_mul_of_pos_left hm D.window_pos).trans ht

end
end SPR.N9.Twelve.Frame.Fifth
