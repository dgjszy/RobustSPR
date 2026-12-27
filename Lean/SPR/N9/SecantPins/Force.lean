import SPR.N9.SecantPins.Contact

/-!
# A lower bound on the moving reciprocal from the unmodified contact
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def slack := (funds C - prices C)/C.v

def forced :=
  left C.K C.v - left C.i C.v + right C.Y C.v - right C.N C.v + right C.O C.v +
    Middle.slope (E C) C.v + 1/C.v + left C.ξ C.v - left C.α C.v -
    left C.ρ C.v - 2*left C.π C.v + right C.y C.v + 2*right C.δ C.v -
    2*slack C + 2*price C

theorem moving : forced C < right C.d C.v := by
  have hh : reserve C < slack C := by
    rw [slack,lt_div_iff₀ C.zero_v]
    linarith only [sharper C]
  have hc := lt_left C.ρc (cv C)
  have hj : right C.j C.v < right C.y C.v :=
    one_div_lt_one_div_of_lt (sub_pos.mpr C.vy) (sub_lt_sub_right C.yj _)
  have hp := charge C
  have hq := qQ C
  have hd := at_pin C
  unfold f g at hd
  unfold reserve at hh
  unfold eB B B₀ at hp
  unfold TwoPrices.Band.Q Q₀ at hq
  unfold forced
  linarith only [hh,hc,hj,hp,hq,hd]

def drive := max (right C.k C.v) (forced C)
theorem below : drive C < right C.d C.v := max_lt
  (one_div_lt_one_div_of_lt (sub_pos.mpr C.vd) (sub_lt_sub_right (C.dx.trans C.xk) _))
  (moving C)

theorem end_eq_right {x : ℝ} (h : C.v < x) :
    toEnd C x = span C * right x C.v - 1 := by
  have hx := sub_pos.mpr h
  unfold toEnd span TwoPrices.right
  field_simp
  ring

def revised := span C * drive C - 1

theorem revised_pos : 0 < revised C := by
  have hh := end_pos C (vk C) (kδ C)
  rw [end_eq_right C (vk C)] at hh
  exact hh.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left
    (le_max_left _ _) (span_pos C).le) le_rfl)

theorem revised_lt : revised C < toEnd C C.d := by
  rw [end_eq_right C C.vd]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (below C) (span_pos C)) _

end
end SPR.N9.SecantPins
