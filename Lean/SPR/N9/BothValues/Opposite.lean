import SPR.N9.BothValues.Transport

/-!
# Pay the transport without estimating the fifth-band contact
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem xO : C.x < C.O := C.xk.trans (kO C)
theorem xh : C.x < C.h := C.xk.trans C.kh
theorem xl : C.x < C.l := (xj C).trans (C.jp.trans (C.pN.trans
  (C.Nδ.trans (C.δq.trans C.ql))))

theorem small_pos : 0 < small_side C :=
  mul_pos (mul_pos (mul_pos (mul_pos (ga C (cv C)) (ga C (ωv C)))
    (ga C C.ηv)) (fa C (xj C))) (fa C C.xk)

theorem pay_three : small_side C < big_side C * g C C.π := by
  have h₁ := g_lt C C.ωr (rv C)
  have h₂ := g_lt C (C.ηξ.trans (C.ξπ.trans (C.πb.trans C.bs))) (sv C)
  have h₃ : g C C.c < g C C.α * g C C.π := by
    have ha : 1 < g C C.α := lt_add_of_pos_right _ (mul_pos (travel_pos C) (left_pos (αv C)))
    exact (g_lt C C.cπ (πv C)).trans (lt_mul_of_one_lt_left (ga C (πv C)) ha)
  have h₄ := f_lt C (vj C) (C.jp.trans (C.pN.trans (C.Nδ.trans (C.δq.trans C.ql))))
  have h₅ := f_lt C (vk C) C.kY
  have hp := mul_pos (ga C (αv C)) (ga C (πv C))
  have hh := mul_lt_mul_of_pos_of_nonneg' h₃ h₁.le (ga C (ωv C)) hp.le
  have hj := mul_lt_mul_of_pos_of_nonneg' hh h₂.le (ga C C.ηv) (mul_pos hp (ga C (rv C))).le
  have hf := mul_lt_mul_of_pos_of_nonneg' h₄ h₅.le (fa C C.xk) (fa C (xl C)).le
  have hm := mul_lt_mul_of_pos_of_nonneg' hj hf.le (mul_pos (fa C (xj C)) (fa C C.xk))
    (mul_pos (mul_pos hp (ga C (rv C))) (ga C (sv C))).le
  unfold small_side big_side
  linarith only [hm]

theorem by_five :
    ratio C * (g C C.i * f C C.h * f C C.O) <
      ratioD C * f C C.n * g C C.π := by
  have hp := mul_pos (ratio_pos C) (mul_pos (mul_pos (ga C (iv C)) (fa C (xh C)))
    (fa C (xO C)))
  apply lt_of_mul_lt_mul_right _ (small_pos C).le
  linarith only [mul_lt_mul_of_pos_left (pay_three C) hp,
    congrArg (fun z => z * g C C.π) (transport C)]

end
end SPR.N9.BothValues
