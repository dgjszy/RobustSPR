import SPR.N9.Concentrate.Slide

/-!
# A single quartic in the final frequency ratio
-/
namespace SPR.N9.LastSeven.Scalar
noncomputable section

open Polynomial
variable {D p y P X Y R : ℝ}

def cap (p : ℝ) := p*(3/4-p)/(1+p)^2

theorem fourth (hp : 0 < p) (hl : p < 3/4) :
    0 < 2-24*p+35*p^2+346*p^3-58*p^4 := by
  have h₁ := mul_pos (sub_pos.mpr hl) (pow_pos hp 3)
  have h₂ := mul_nonneg hp.le (sq_nonneg (p-1/8))
  have h₃ := sq_nonneg (p-459/3520)
  linarith only [h₁,h₂,h₃,pow_pos hp 3]

theorem final_gap (hp : 0 < p) (hl : p < 3/4) :
    (6-8*p)/7 + 4*cap p/(1+2*cap p) < 1/(1+cap p) := by
  have hu := sub_pos.mpr hl
  have hk : 0 < cap p := by unfold cap; positivity
  field_simp
  unfold cap
  field_simp
  linarith only [mul_pos (fourth hp hl) (by positivity : 0 < (1+p)^2),fourth hp hl]

theorem gap (hp : 0 < p) (hy : p < y) (hl : y < 3/4)
    (hd : 0 < D) (he : D*(1+p)*(1+y) < p*(3/4-y)) :
    2*((3-4*y)/7 + 2*D/(1+2*D)) < 1/(1+D)-y+p := by
  have hh : D < cap p := by
    rw [cap,lt_div_iff₀ (by positivity)]
    linarith only [he,mul_pos (mul_pos hd (by positivity : 0 < 1+p)) (sub_pos.mpr hy),
      mul_pos hp (sub_pos.mpr hy)]
  have hu := hd.trans hh
  have h₁ : 4*D/(1+2*D) < 4*cap p/(1+2*cap p) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hh]
  have h₂ := one_div_lt_one_div_of_lt (by positivity : 0 < 1+D)
    (add_lt_add_right hh 1)
  rw [show 4*D/(1+2*D) = 2*(2*D/(1+2*D)) by ring] at h₁
  linarith only [final_gap hp (hy.trans hl),h₁,h₂,hy]

end
end SPR.N9.LastSeven.Scalar
