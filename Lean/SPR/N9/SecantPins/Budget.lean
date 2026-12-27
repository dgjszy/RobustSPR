import SPR.N9.SecantPins.Identity

/-!
# Reduce the terminal allocation to one concave quadratic
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

abbrev z := fall C C.q C.δ
abbrev baseA := grow C C.ρ C.δ
abbrev baseB := grow C C.π C.δ

def money := span C * ((funds C-prices C)/C.v)

theorem positive : 0 < z C := falling C C.δq (vδ C)

theorem less_one : z C < 1 := sub_lt_self _ (mul_pos (span_pos C) (right_pos (vq C)))

theorem z_eq : z C = span C * (right C.δ C.v-right C.q C.v) := by
  have h := sub_pos.mpr (vδ C)
  unfold z fall TwoPrices.right span
  field_simp

theorem amount :
    grow C C.a C.δ-baseA C + 2*(grow C C.b C.δ-baseB C) + 2*z C < money C := by
  have hh : reserve C < (funds C-prices C)/C.v := by
    rw [lt_div_iff₀ C.zero_v]
    linarith only [sharper C]
  have h := mul_lt_mul_of_pos_left hh (span_pos C)
  have hp := mul_pos (span_pos C) (show 0 < right C.y C.v-right C.p C.v from
    sub_pos.mpr (pP C))
  rw [money,z_eq]
  unfold reserve at h
  unfold baseA baseB grow span at *
  linarith only [h,hp]

theorem sorted : grow C C.a C.δ < baseB C :=
  add_lt_add_right (mul_lt_mul_of_pos_left (lt_left (C.aξ.trans C.ξπ)
    (πv C)) (span_pos C)) _

theorem base_gain : baseB C < grow C C.b C.δ :=
  add_lt_add_right (mul_lt_mul_of_pos_left (Bb C) (span_pos C)) _

theorem z_small : 2*z C < money C := by
  have ha : baseA C < grow C C.a C.δ :=
    add_lt_add_right (mul_lt_mul_of_pos_left (lt_left (ρa C) (av C)) (span_pos C)) _
  linarith only [amount C,base_gain C,ha]

theorem bpos : 0 < baseB C := growing C (πv C) (vδ C)
theorem apos : 0 < baseA C := growing C (ρv C) (vδ C)

theorem quadratic :
    leftTerm C < baseB C * ((baseA C + money C - 2*z C)*z C) := by
  have h := mul_lt_mul_of_pos_right (amount C) (bpos C)
  have hi := mul_pos (sub_pos.mpr (sorted C)) (sub_pos.mpr (base_gain C))
  have hj := mul_pos (bpos C) (sub_pos.mpr (base_gain C))
  rw [leftTerm,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (positive C)
  linarith only [h,hi,hj]

end
end SPR.N9.SecantPins
