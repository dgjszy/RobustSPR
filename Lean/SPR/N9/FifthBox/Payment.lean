import SPR.N9.FifthBox.Price

/-!
# Eliminate the outer root charge and retain the width deficit
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

variable {q z : ℝ} (r : p.Reading q z)
include r


theorem Reading.small_product : p.a*q < p.o := by
  have h := r.budget
  unfold paid at h
  have := p.op
  field_simp at h
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (r.zo.trans p.ot)).le
  linarith only [h,mul_pos r.zp (sub_pos.mpr p.ot)]

theorem Reading.spend :
    p.paid q z + p.a*(q-p.o)/p.o + (1-p.o)*z/p.o < 1-p.a := by
  have h := r.small_product
  have := p.op
  unfold paid
  field_simp
  linarith only [mul_lt_mul_of_pos_right h r.zp]

theorem Reading.fees :
    p.l*p.h ≤ 4*(p.o*p.l^2) ∧
      p.l*p.h ≤ 4*(p.o*p.l^2)*((1-p.a)/(1-p.o)) := by
  have hh : p.h ≤ 4*p.l*z := by
    apply le_of_mul_le_mul_left _ p.ap
    linarith only [r.limit]
  have hp := mul_pos p.ap (sub_pos.mpr r.oq)
  have h₁ : (1-p.o)*z/p.o < 1-p.a := by
    linarith only [r.spend,r.budget,div_pos hp p.op]
  rw [div_lt_iff₀ p.op] at h₁
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh p.lp.le,
      mul_lt_mul_of_pos_left r.zo (sq_pos_of_pos p.lp)]
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr p.ot)]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_pos p.lp (sub_pos.mpr p.ot)).le,
    mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos p.lp)]

theorem Reading.lower :
    p.U < p.o/p.a*p.s + p.l*p.h := by
  have h : 0 < (p.l+p.o)*(1-p.o)*(1+p.a*p.o)*(1-p.a*p.l) :=
    mul_pos (mul_pos (mul_pos (add_pos p.lp p.op) (sub_pos.mpr p.ot))
      (add_pos one_pos (mul_pos p.ap p.op))) (sub_pos.mpr p.al)
  have hh := r.outer.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left
    (mul_lt_mul_of_pos_left r.oq (mul_pos p.ap p.lp)) 1) h)
  rw [← sub_lt_iff_lt_add,div_mul_eq_mul_div,lt_div_iff₀ p.ap]
  unfold U s
  linarith only [hh]

end Point

end
end SPR.N9.FifthBox
