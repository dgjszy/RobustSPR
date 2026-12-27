import SPR.N8.Projection566.Slope
import SPR.N8.Projection566.Middle

/-!
# Cancellation at the small contact and the narrow late end
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem rX : 0 < 1-P.r*P.X :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.rp P.X1).trans (P.ra.trans P.a1))
theorem aX : 0 < 1-P.a*P.X :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.ap P.X1).trans P.a1)
theorem cX : 0 < 1-P.c*P.X :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.cp P.X1).trans P.c1)
theorem eX : 0 < 1-P.e*P.X :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.ep P.X1).trans P.e1)
theorem Fp : 0 < P.invf P.e P.X :=
  div_pos (mul_pos P.rX (sub_pos.mpr P.gX)) (mul_pos P.cX P.eX)

def main := P.e*P.c*P.X^2/(P.g*(1-P.e*P.X)*(1-P.c*P.X))
theorem main_pos : 0 < P.main := div_pos (mul_pos (mul_pos P.ep P.cp) (sq_pos_of_pos P.Xp))
  (mul_pos (mul_pos P.gp P.eX) P.cX)

theorem cancel :
    P.main * (P.H/P.M) * ((1-P.g*P.X)/(P.M*(1-P.X))) *
      ((P.I-P.X)/(P.D-P.X)) < P.q := by
  have h₁ := P.Mp
  have h₂ := P.Hp
  have h₃ := P.ap
  have h₄ := sub_pos.mpr P.X1
  have h₅ := P.aX
  have h₆ := sub_pos.mpr P.XI
  have h₇ := sub_pos.mpr P.XD
  have h₈ := div_pos h₆ h₇
  have he := sub_pos.mpr P.gX
  have hx := P.Xp
  have hy := P.cX
  have hw := P.eX
  have ht := P.ep
  have hc := P.cp
  have hg := P.gp
  have hm := (div_lt_iff₀ h₁).mpr (P.RX.trans_eq (mul_comm _ _))
  have hh := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hm (div_pos h₂ h₁)) P.Fp) h₈).trans P.last_charge
  rw [R, invf, μ_eq, p] at hh
  unfold main
  field_simp at hh ⊢
  have hf := sub_lt_sub_left (mul_lt_mul_of_pos_right P.ra P.Xp) 1
  rw [mul_comm P.X P.r, mul_comm P.X P.g, mul_comm P.X P.c, mul_comm P.X P.e] at hh
  rw [mul_comm P.X P.g, mul_comm P.X P.c, mul_comm P.X P.e]
  rw [div_lt_iff₀ (mul_pos hy hw)] at hh ⊢
  have hl := mul_lt_mul_of_pos_left hf (show 0 <
    P.H*P.X^2*(1-P.g*P.X)*P.c*P.e*(P.I-P.X) by positivity)
  apply lt_of_mul_lt_mul_left _ h₅.le
  linear_combination hh + hl

end Profile

end
end SPR.N8.Projection566
