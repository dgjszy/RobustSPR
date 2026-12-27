import SPR.N9.SecantPins.Rolle

/-!
# Retain the forced loss from each of the two intervening roots
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def penalty (t : ℝ) := (C.K-C.i)/affine C t

theorem reduced {t : ℝ} (ht : t ∈ Ioo C.u C.v) (he : f C t = g C t) :
    left C.a t + left C.α t - 1/t + left C.b t + (left C.b t-left C.ξ t) +
      (right C.k t-right C.Y t) + (right C.N t-right C.O t) + penalty C t <
      Middle.slope (E C) t + right C.p t + 2*right C.q t := by
  have ha := (au C).trans ht.1
  have hd := ht.2.trans C.vd
  have hj := ht.2.trans (vj C)
  have h₁ := lt_left C.ca ha
  have h₄ : right C.k t < right C.d t := one_div_lt_one_div_of_lt
    (sub_pos.mpr hd) (sub_lt_sub_right (C.dx.trans C.xk) _)
  have h₅ : right C.p t < right C.j t := one_div_lt_one_div_of_lt
    (sub_pos.mpr hj) (sub_lt_sub_right C.jp _)
  have h₈ : (C.i-C.K)/affine C t = -penalty C t := by
    rw [penalty,← neg_div,neg_sub]
  unfold f g at he
  linarith only [h₁,h₄,h₅,h₈,he]

def toll := (C.K-C.i)/((C.K-C.π)*(C.v-C.i))

theorem toll_pos : 0 < toll C := div_pos (sub_pos.mpr C.iK)
  (mul_pos (sub_pos.mpr ((πu C).trans (uK C))) (sub_pos.mpr (iv C)))

theorem penalty_paid {t : ℝ} (ht : t ∈ Ioo C.u C.v) : C.π*toll C < t*penalty C t := by
  have he : affine C t < (C.K-C.π)*(C.v-C.i) := by
    unfold affine
    linarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr C.iK),
      mul_pos (sub_pos.mpr (πu C)) (sub_pos.mpr (iv C))]
  have hh : toll C < penalty C t :=
    div_lt_div_of_pos_left (sub_pos.mpr C.iK) (affine_pos ht.2.le) he
  exact mul_lt_mul_of_pos_left hh (πpos C) |>.trans
    (mul_lt_mul_of_pos_right ((πu C).trans ht.1) ((toll_pos C).trans hh))

end
end SPR.N9.SecantPins
