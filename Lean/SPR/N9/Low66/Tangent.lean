import SPR.N9.Low66.Endpoints

/-!
# A single tangent replaces three parameter cuts in the pole budget
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 1/4 ≤ y) (h : x+y < 1) :
    4*y-1 ≤ r (x+y)-2*r x := by
  have hx' : x < 1 := by linarith only [h,hy]
  have he {u : ℝ} (hu : u < 1) :
      r u = 4*u-1+(2*u-1)^2/(1-u) := by
    rw [r]
    have := sub_pos.mpr hu
    field_simp
    ring
  rcases le_total x (1/2) with h₀|h₀
  · have hl : r x ≤ 2*x := by
      rw [r,div_le_iff₀ (sub_pos.mpr hx')]
      linarith only [mul_le_mul_of_nonneg_left h₀ hx.le]
    linarith only [hl,he h,div_nonneg (sq_nonneg (2*(x+y)-1))
      (sub_nonneg.mpr h.le)]
  have hh₁ : 2*(2*x-1)^2+(4*x-2)*(1-x) ≤ (2*(x+y)-1)^2 := by
    linarith only [pow_le_pow_left₀ (by linarith only [h₀] : 0 ≤ 2*x-1+1/2)
      (by linarith only [hy] : 2*x-1+1/2 ≤ 2*(x+y)-1) 2,h₀]
  have hb : (2*(2*x-1)^2+(4*x-2)*(1-x))/(1-x) ≤ (2*(x+y)-1)^2/(1-(x+y)) :=
    (div_le_div_of_nonneg_right hh₁ (sub_nonneg.mpr hx'.le)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr h)
        (by linarith only [hy]))
  rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hx').ne',mul_div_assoc] at hb
  linarith only [hb,he h,he hx']

theorem trial {s : ℝ} (hs : 0 < s) (hu : 10*s < 7) :
    Test s 2 (13/5) (max 0 (4*s-1)) := by
  have ha : max 0 (4*s-1) ≤ 9/5 := max_le (by norm_num) (by linarith only [hu])
  refine ⟨by norm_num,by norm_num,le_max_left ..,hu,by linarith only [ha],
    le_trans ?_ (le_max_right ..),le_trans ?_ (add_le_add_left (le_max_right ..) _)⟩
  · field_simp
    linarith only [sq_nonneg (400*s-163)]
  field_simp
  linarith only [sq_nonneg (72*s-17)]

end
end SPR.N9.Low66
