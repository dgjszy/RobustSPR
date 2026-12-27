import SPR.N9.BothValues.Rate

/-!
# Dimensionless costs of reaching the third contact on the right
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def P := right C.y C.v
def span := drop C C.y
theorem Ppos : 0 < P C := right_pos C.vy
theorem span_pos : 0 < span C := drop_pos C C.vy

theorem relative :
    cross C C.y * ((P C+left C.ρ C.v)*span C) =
      cross C C.v * ((P C+left C.η C.v)*(P C-right C.O C.v)) := by
  have hv := C.zero_v
  have he := sub_pos.mpr C.ηv
  have hr := sub_pos.mpr (ρv C)
  have hy := C.zero_y
  have hh := sub_pos.mpr C.vy
  have ht := sub_pos.mpr ((ρv C).trans C.vy)
  have ho := sub_pos.mpr (vO C)
  rw [span,drop_eq C C.vy]
  unfold cross P TwoPrices.left TwoPrices.right
  field_simp
  ring

theorem available :
    (P C+left C.ρ C.v)*span C <
      (1-fraction C)*(P C+left C.η C.v)*(P C-right C.O C.v) := by
  have hh := mul_pos (add_pos (Ppos C) (left_pos (ρv C))) (span_pos C)
  have hp : 0 < cross C C.v := div_pos (mul_pos (sub_pos.mpr C.ηv)
    (sub_pos.mpr (vO C))) (mul_pos (sub_pos.mpr (ρv C)) C.zero_v)
  have h := mul_lt_mul_of_pos_right ((ordered C).trans_lt (rebate C)) (residual C)
  rw [charge] at h
  have h' := (mul_lt_mul_of_pos_left (lt_add_of_pos_right 1 (ratio_pos C)) hp).trans h
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_lt_mul_of_pos_right h' hh,
    congrArg (fun z => z * (1-fraction C)) (relative C)]

theorem o_lt : right C.O C.v < P C := across C C.vy C.yO

theorem above :
    span C * drop C C.O < rise C C.η * (P C-right C.O C.v) := by
  have h₁ : span C < P C + left C.ρ C.v :=
    add_lt_add_right (sub_pos.mp (rise_pos C (ρ_pos C) (ρv C))) _
  have h₂ := (mul_lt_mul_of_pos_right h₁ (span_pos C)).trans (available C)
  have h₃ := mul_pos (fraction_pos C) (mul_pos (add_pos (Ppos C) (left_pos C.ηv))
    (sub_pos.mpr (o_lt C)))
  unfold span drop rise P at *
  linarith only [h₂,h₃]

end
end SPR.N9.BothValues
