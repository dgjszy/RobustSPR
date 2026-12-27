import SPR.N9.DoubleFour.Scale

/-!
# A common obstruction for the regular and both terminal orientations
-/

namespace SPR.N9.DoubleFour

noncomputable section


open SPR.N8.Horizontal Scale

namespace Source
variable {E : Layout}

private theorem left_anchor :
    left E E.a * left E E.b / (right E E.u * right E E.v) = anchor E E.c / span E := by
  unfold left right anchor
  rw [← neg_sub E.u E.c,← neg_sub E.v E.c,neg_mul_neg]
  have := pos E
  have := sub_pos.mpr E.cu
  have := sub_pos.mpr E.cv
  change _ = ((E.c-E.a)*(E.c-E.b)*span E / _) / _
  field_simp

private theorem right_anchor :
    (right E E.d + left E E.a) * (right E E.d + left E E.b) * (1 - right E E.d) /
      ((right E E.d - right E E.u) * (right E E.d - right E E.v)) =
        anchor E E.d / span E := by
  rw [add,add,before,sub,sub,anchor]
  have := pos E
  have := sub_pos.mpr E.ud
  have := sub_pos.mpr E.vd
  field_simp

private theorem price_eq :
    left E E.a * left E E.b ^ 2 / (left E E.α * right E E.u * right E E.v) =
      price E / span E := by
  have := pos E
  have := sub_pos.mpr E.cu
  have := sub_pos.mpr E.cv
  have := sub_pos.mpr E.αc
  unfold left right price
  change _ = ((E.c-E.a)*(E.c-E.b)^2*span E / _) / _
  field_simp

variable (F : Source E)
include F

/-- Six physical marks and the fourth-cell charge cannot coexist. -/
theorem impossible : False := by
  let x := span E
  let y := E.w-E.d
  have hx : 0 < x := pos E
  have hy : 0 < y := sub_pos.mpr E.dw
  have hm := Real.sqrt_pos.mpr (mul_pos hx hy)
  let s := Real.sqrt (x*y)/x
  have hs : s^2 = 1-right E E.d := by
    rw [before,show s^2 = x*y/x^2 by unfold s; rw [div_pow,Real.sq_sqrt (mul_pos hx hy).le]]
    change x*y/x^2 = y/x
    field_simp
  have ht : right E E.d < 1 := sub_pos.mp (by rw [before]; exact div_pos hy hx)
  refine Frame.impossible ⟨left E E.a,left E E.b,left E E.α,center E,right E E.u,
    right E E.v,right E E.d,s,left_pos E E.bc,left_lt E E.αb,left_lt E E.aα,
    left_lt E E.ap,right_pos E E.cu,right_lt E E.uv,right_lt E E.vd,ht,
    div_pos hm hx,hs,F.ep',?_,?_,F.initial',F.diff',F.paid'⟩
  · rw [price_eq]
    change (1+Real.sqrt (x*y)/x)^2 < price E/x
    have hg : (x+Real.sqrt (x*y))^2 < price E*x := F.gain
    rw [← mul_lt_mul_iff_right₀ (pow_pos hx 2)]
    convert hg using 1 <;> field_simp
  rw [left_anchor,right_anchor]
  exact div_lt_div_of_pos_right F.grow hx

end Source

end
end SPR.N9.DoubleFour

