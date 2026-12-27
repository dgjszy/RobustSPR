import SPR.N9.CommonCubic.Reconstruct

/-!
# Three strictly positive contributions and the unused first true root
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

theorem first_pos : 0 < first C := left_pos (πv C)
theorem last_pos : 0 < last C := right_pos (vδ C)
theorem middle_pos : 0 < middle C := right_pos C.vγ

theorem beyond : middle C < right C.d C.v :=
  one_div_lt_one_div_of_lt (sub_pos.mpr C.vd)
    (sub_lt_sub_right (C.dx.trans (C.xk.trans (kγ C))) _)

theorem inside : last C < right C.j C.v ∧ right C.j C.v < middle C :=
  ⟨one_div_lt_one_div_of_lt (sub_pos.mpr (vj C))
    (sub_lt_sub_right (C.jp.trans (pδ C)) _),
    one_div_lt_one_div_of_lt (sub_pos.mpr C.vγ)
    (sub_lt_sub_right ((γy C).trans C.yj) _)⟩

theorem early_pos : 0 < early C := by
  rw [early,read_first,pulse]
  have hc : -first C + left C.c C.v < 0 := by
    linarith only [show left C.c C.v < first C from lt_left C.cπ (πv C)]
  have h := neg_neg_of_pos (first_pos C)
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr (separated C)))
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hc
      (sub_neg.mpr (h.trans (right_pos C.vd)))) (sub_neg.mpr (h.trans (right_pos (vj C)))))

theorem late_pos : 0 < late C := by
  rw [late,read_last,pulse,mul_assoc (last C + _)]
  exact mul_pos (add_pos (first_pos C) (middle_pos C))
    (mul_pos (add_pos (last_pos C) (left_pos (cv C)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr ((separated C).trans (beyond C)))
        (sub_neg.mpr (inside C).1)))

theorem inner_pos : 0 < inner C := by
  rw [inner,read_middle,pulse]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (add_pos (first_pos C) (last_pos C)))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (add_pos (middle_pos C) (left_pos (cv C)))
      (sub_neg.mpr (beyond C))) (sub_pos.mpr (inside C).2))

theorem read_low :
    scale C * raw C C.ρ (-left C.ρ C.v) = rebuilt C (-left C.ρ C.v) := by
  have hξ := C.ρη.trans C.ηξ
  have hK := hξ.trans (C.ξπ.trans (πK C))
  have hN := hξ.trans (C.ξπ.trans (πN C))
  have hn : (C.H false).eval C.ρ < 0 := by
    rw [C.Hplus]
    exact mul_neg_of_pos_of_neg (C.lead_pos _ _) (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
        (C.origin.trans (C.ωα.trans C.αρ)) (sub_neg.mpr hξ))
        (sub_neg.mpr hK)) (sub_neg.mpr hN))
  rw [reading C (by simp [C.Fplus]) hn.ne, reconstruct]
  rw [TwoPrices.left,← neg_sub C.v C.ρ,neg_mul_neg,one_div,
    inv_mul_cancel₀ (sub_pos.mpr (ρv C)).ne']

end
end SPR.N9.CommonCubic
