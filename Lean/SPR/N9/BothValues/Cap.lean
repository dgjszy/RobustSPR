import SPR.N9.BothValues.Pair

/-!
# Use the degree deficit in the upper estimate of the third weak pole
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def norm := Real.sqrt (2*rise C C.π ^ 2 + span C ^ 2 + 2*drop C C.δ ^ 2)
def ceilingH := norm C + 2*span C + 2*drop C C.δ - 2*rise C C.π

theorem norm_sq :
    norm C ^ 2 = 2*rise C C.π ^ 2 + span C ^ 2 + 2*drop C C.δ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem comp_radius : radius C < norm C + 2*Z C := by
  have h₀ : 0 ≤ norm C := Real.sqrt_nonneg _
  have hπ : rise C C.π < norm C := by
    apply lt_of_pow_lt_pow_left₀ 2 h₀
    linarith only [norm_sq C,sq_nonneg (rise C C.π),sq_nonneg (drop C C.δ),
      sq_pos_of_pos (span_pos C)]
  have h₁ := Zpos C
  have hr : radius C ^ 2 = 5*Z C ^ 2+2*B C ^ 2+P C ^ 2+2*Q C ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hu : span C = P C+Z C := rfl
  have he : drop C C.δ = Q C+Z C := rfl
  have hx : rise C C.π = B C-Z C := rfl
  have h := norm_sq C
  rw [hu,he,hx] at h
  rw [hx] at hπ
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [hr,h,mul_lt_mul_of_pos_left hπ h₁,mul_pos h₁ (Ppos C),
    mul_pos h₁ (show 0 < Q C from right_pos (vδ C))]

theorem cap_weak :
    weakH C + Z C + loss C < ceilingH C := by
  have hh : H₀ C < TwoPrices.Band.H C + TwoPrices.Band.budget C := by
    have h := TwoPrices.Band.paid C
    unfold TwoPrices.Band.debit eH at h
    linarith only [h,pos_a C,pos_b C,pos_r C,pos_p C,pos_q C,pos_l C]
  have hp := comp_radius C
  unfold TwoPrices.Band.budget at hh
  unfold weakH ceilingH span drop rise loss Z
  unfold H₀ TwoPrices.Band.H B TwoPrices.Band.P TwoPrices.Band.Q TwoPrices.Band.Z at hh
  unfold Z at hp
  linarith only [hp,hh]

theorem order_rise :
    rise C C.π * span C < unit C * drop C C.O := by
  have h : drop C C.O < drop C C.δ := add_lt_add_left (across C (vδ C) C.δO) _
  apply lt_of_mul_lt_mul_left _ (drop_pos C (vO C)).le
  linarith only [small_debit C,mul_lt_mul_of_pos_left h
    (mul_pos (rise_pos C (πpos C) (πv C)) (span_pos C))]

theorem rise_low :
    rise C C.π + span C < unit C := by
  have h : P C-right C.O C.v = span C-drop C C.O := by
    unfold P span drop
    ring
  have he := enough C
  rw [h] at he
  apply lt_of_mul_lt_mul_left _ (drop_pos C (vO C)).le
  linarith only [he,order_rise C]

end
end SPR.N9.BothValues
