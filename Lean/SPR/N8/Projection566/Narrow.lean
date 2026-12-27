import SPR.N8.Projection566.Cancel

/-!
# Two bounds which remain useful when the terminal distance is small
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem distance_id : P.distance*(1-P.g*P.X) = P.M*P.X :=
  div_mul_cancel₀ _ (sub_pos.mpr P.gX).ne'

theorem distance_aux :
    P.distance*(1-P.X) < P.M*P.X + P.X*(1-P.N) := by
  have h := mul_lt_mul_of_pos_left P.small_x P.Xp
  unfold o at h
  linarith only [h, P.distance_id]

theorem distance_bound₂ :
    P.distance < 1+2*P.M*P.X/(1-P.X) := by
  have h := sub_pos.mpr P.X1
  rw [← mul_lt_mul_iff_left₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  have hh := P.distance_aux
  rw [P.N_eq] at hh
  linarith only [hh, mul_pos (sub_pos.mpr P.X1) (mul_pos P.Mp P.Xp), sq_nonneg (1-P.X)]

def upper := 4*(1-P.c*P.X) + P.g*P.X*P.M + 2*P.g*P.X*(1-P.N)

theorem upper_bound : P.M/P.H * (1-P.c*P.X) < P.upper := by
  have hg := mul_pos P.gp P.Xp
  have he := mul_lt_mul_of_pos_left P.loss_x hg
  have hm := mul_lt_mul_of_pos_left P.distance_aux P.gp
  have hs := mul_lt_mul_of_pos_right P.B4_simple P.cX
  unfold upper
  linarith only [he, hm, hs]

theorem slope_gap :
    P.g+1/P.Θ < (1-P.g*P.X)/(P.D-P.X) := by
  have hh := P.D_cap
  have hp := P.θp
  have hg := P.gp
  rw [lt_div_iff₀ (by positivity)] at hh
  rw [lt_div_iff₀ (sub_pos.mpr P.XD)]
  field_simp
  linarith only [hh, P.NX]

theorem edge :
    P.main * (P.H/P.M) * ((P.I-P.X)/(1-P.X)) * (P.g+1/P.Θ) < P.q*P.M := by
  have he := (mul_lt_mul_of_pos_left P.slope_gap (mul_pos
    (mul_pos P.main_pos (div_pos P.Hp P.Mp))
    (div_pos (sub_pos.mpr P.XI) (sub_pos.mpr P.X1))))
  apply he.trans
  have hm := P.Mp
  convert mul_lt_mul_of_pos_right P.cancel hm using 1
  field_simp

end Profile

end
end SPR.N8.Projection566
