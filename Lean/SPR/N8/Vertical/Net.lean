import SPR.N8.Vertical.Joint

/-!
# Lower bounds for the price of a left reading
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

/-- The factor h can replace r since the other factors are positive. -/
theorem compare {l d c : ℝ} (hl : 0 ≤ l) (ht : l < 1)
    (hd : 0 < d) (hc : 0 ≤ c)
    (hh : c * (1 + F.C.e * (F.x * l)) ^ 2 ≤
      d * ((1 + F.I * (F.x * l)) * (1 + F.P * F.x) * (1 + F.O * (F.x * l)))) :
    c * (1 - l) * (1 - F.a) * (F.k + l) * (F.k + F.h) * (1 + F.x * l) ^ 4 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (F.k + F.h * l) ^ 2 * (1 + F.x) ^ 3 * d := by
  have h₁ := F.left_bound ((mul_le_mul_of_nonneg_left F.far F.sp.le).trans F.nh.le)
    F.nh.le hl ht
  have h_0 := F.xp
  have h_1 := F.kp
  have h_2 := F.hp
  have h_3 := F.C.ep
  have he := sub_pos.mpr ht
  have ha := sub_pos.mpr F.at'
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (1+F.C.e*(F.x*l)))
  have h₂ := mul_le_mul hh (add_le_add_right F.hr.le F.k)
    (by positivity) (le_trans (by positivity) hh)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (1-l)*(1-F.a)*(F.k+l)*(1+F.x*l)^4 by positivity)
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h₃) ?_
  · ac_rfl
  · convert mul_lt_mul_of_pos_left h₁ hd using 1 <;> simp only [mul_left_comm,mul_comm,mul_assoc]

theorem net {l : ℝ} (hl : 0 ≤ l) (ht : l < 1) :
    (1 + F.a * F.k * F.η * F.τ) * (1 - l) * (1 - F.a) * (F.k + l) * (F.k + F.h) * (1 + F.x *
      l) ^ 4 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (F.k + F.h * l) ^ 2 * (1 + F.x) ^ 3 *
      (1 + (F.x + F.j) * l / 8) := by
  have he : F.m * F.x = F.a*F.k*F.η*F.τ := by
    have := F.wp
    have := F.kp
    rw [Scale.m,Scale.x,F.level]
    field_simp
  have hh := F.joint hl ht.le
  rw [he] at hh
  have h_0 := F.xp
  have h_1 := F.ap
  have h_2 := F.kp
  have h_3 := F.ep
  have h_4 := F.tp
  have := F.up.trans_le F.ju
  exact F.compare hl ht (by positivity) (by positivity) hh

theorem plain {l : ℝ} (hl : 0 ≤ l) (ht : l < 1) :
    (1 - l) * (1 - F.a) * (F.k + l) * (F.k + F.h) * (1 + F.x * l) ^ 3 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (F.k + F.h * l) ^ 2 * (1 + F.x) ^ 3 := by
  have h_0 := F.xp
  have h_1 := F.IP
  have h_2 := F.PP
  have h_3 := F.OP
  have h_4 := F.C.ep
  have hb : 1+F.C.e*(F.x*l) ≤ 1+F.O*(F.x*l) :=
    add_le_add_right (mul_le_mul_of_nonneg_right F.hard.le (by positivity)) 1
  have hi : 1 ≤ (1+F.I*(F.x*l))*(1+F.P*F.x) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have hh : 1*(1+F.C.e*(F.x*l))^2 ≤
      (1+F.x*l)*((1+F.I*(F.x*l))*(1+F.P*F.x)*(1+F.O*(F.x*l))) := by
    rw [one_mul,sq]
    exact mul_le_mul (hb.trans (add_le_add_right (mul_le_of_le_one_left
      (by positivity) F.ot.le) 1))
      (hb.trans (le_mul_of_one_le_left (by positivity) hi)) (by positivity) (by positivity)
  have hh' := F.compare hl ht (by positivity) zero_le_one hh
  rw [one_mul,pow_succ _ 3,← mul_assoc] at hh'
  exact lt_of_mul_lt_mul_right hh' (by positivity)

end Full

end
end SPR.N8.Vertical
