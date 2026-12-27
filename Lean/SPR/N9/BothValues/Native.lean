import SPR.N9.BothValues.Cap
import SPR.N9.FifthBox.Combine

/-!
# Choose the three admissible coordinates on the shifted physical chart
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

open FifthBox

structure Units (p : Point) (q z : ℝ) : Prop where
  q : drop C C.δ = span C * q
  z : Z C = span C * z
  o : drop C C.O = span C * p.o
  b : rise C C.π = unit C * p.a * p.o
  t : span C = unit C * p.a * p.l
  e : loss C = unit C * p.a * p.h

theorem good_order :
    drop C C.O / rise C C.π + drop C C.O / span C < 1 := by
  have hb := rise_pos C (πpos C) (πv C)
  have hs := span_pos C
  have h : P C-right C.O C.v = span C-drop C C.O := by
    unfold P span drop
    ring
  have he := enough C
  rw [h] at he
  field_simp
  linarith only [he]

theorem chart : ∃ (p : Point) (q z : ℝ), Units C p q z := by
  have hb := rise_pos C (πpos C) (πv C)
  have hs := span_pos C
  have hu := unit_pos C
  have ho := drop_pos C (vO C)
  let a := (rise C C.π * span C)/(unit C * drop C C.O)
  have ha : 0 < a := div_pos (mul_pos hb hs) (mul_pos hu ho)
  have hh : a < 1 := (div_lt_one (mul_pos hu ho)).mpr (order_rise C)
  refine ⟨⟨_,_,a,loss C/(unit C*a),div_pos ho hb,div_pos ho hs,ha,
    div_nonneg (loss_pos C) (mul_pos hu ha).le,good_order C,hh⟩,
    drop C C.δ/span C,Z C/span C,?_⟩
  constructor
  · exact (mul_div_cancel₀ _ hs.ne').symm
  · exact (mul_div_cancel₀ _ hs.ne').symm
  · exact (mul_div_cancel₀ _ hs.ne').symm
  · dsimp only [a]
    field_simp
  · dsimp only [a]
    field_simp
  exact (mul_div_cancel₀ _ (mul_pos hu ha).ne').symm

end
end SPR.N9.BothValues
