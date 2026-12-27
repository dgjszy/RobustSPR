import SPR.N9.Floor.Second

/-!
# A single affine bound keeps the displacement U minus X
-/
namespace SPR.N9.Floor.Data
noncomputable section
variable (P : Data)

theorem third_bound :
    (P.U + P.e) * P.e + (P.U - P.X) * (P.K / P.E) < (P.C - P.X) * P.K := by
  have h₁ : (P.X + 1 - P.X / P.E) * P.e < (P.C - P.U) * P.K := by
    have hp := P.Ep
    have hu := sub_pos.mpr P.hu
    have ha := P.third
    unfold K e base r
    field_simp at ha ⊢
    linarith only [ha]
  have he := mul_pos (mul_pos (sub_pos.mpr P.XU)
    (sub_pos.mpr (P.e1.trans P.K1))) (sub_pos.mpr P.E1)
  have hp := P.Ep
  have hl := P.loss
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_add,← mul_assoc P.E (P.U - P.X),mul_right_comm P.E (P.U - P.X),
    mul_div_cancel₀ _ hp.ne']
  have h₂ := mul_lt_mul_of_pos_left h₁ hp
  rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne'] at h₂
  linarith only [h₂,he,congrArg (fun x => x * P.e) hl]

theorem small_d : P.d < P.C - P.X := by
  rw [d,div_lt_iff₀ P.Kp]
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr P.XU)
    (div_pos P.Kp P.Ep))).trans P.third_bound

theorem squeeze : P.U + P.e < P.K * P.W P.E := by
  have he : 1 - P.X / P.E = P.e + (P.U - P.X) / P.E := by
    rw [e,sub_div]
    ring
  have ha := mul_lt_mul_of_pos_right P.upper P.Kp
  rw [he,add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at ha
  have hb := mul_lt_of_lt_one_right
    (mul_pos (div_pos (sub_pos.mpr P.XU) P.Ep) P.Kp) (P.cap P.E1)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
  rw [mul_right_comm (P.U - P.X) (P.W P.E)] at ha
  have hh : (P.U - P.X) * (P.K / P.E) = (P.U - P.X) * P.K / P.E :=
    (mul_div_assoc _ _ _).symm
  apply lt_of_mul_lt_mul_right _ P.ep.le
  linarith only [P.third_bound,ha,hb,hh]

theorem priceK :
    (P.U + P.e) * P.base P.E < P.K * (P.base P.E - P.r * P.h * (P.E - 1)) := by
  have hh := P.squeeze
  have hd := P.bp P.E1
  unfold W at hh
  field_simp at hh
  linarith only [hh]

end
end SPR.N9.Floor.Data
