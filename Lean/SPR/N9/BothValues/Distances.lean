import SPR.N9.BothValues.Native

/-!
# Homogeneous coordinates of the true-root gaps
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

open FifthBox

namespace Units
variable {C : Layout} {p : Point} {q z : ℝ} (m : Units C p q z)
include m


theorem positive : 0 < z := pos_of_mul_pos_right ((Zpos C).trans_eq m.z) (span_pos C).le

theorem small_z : z < p.o := by
  apply lt_of_mul_lt_mul_left _ (span_pos C).le
  rw [← m.z,← m.o]
  exact lt_add_of_pos_left _ (right_pos (vO C))

theorem order_q : p.o < q := by
  apply lt_of_mul_lt_mul_left _ (span_pos C).le
  rw [← m.q,← m.o]
  exact add_lt_add_left (across C (vδ C) C.δO) _

theorem small_q : q < 1 := by
  apply lt_of_mul_lt_mul_left _ (span_pos C).le
  rw [← m.q,mul_one]
  exact add_lt_add_left (q_lt C) _

theorem deficit : p.a*p.h ≤ 4*(p.a*p.l*z) := by
  apply le_of_mul_le_mul_left _ (unit_pos C)
  have h := loss_le C
  rw [m.e,m.z,m.t] at h
  linarith only [h]

theorem G₁ : P C+B C = unit C*p.a*(p.l+p.o) := by
  have h : P C+B C = span C + rise C C.π := by unfold span P B drop rise;ring
  rw [h,m.t,m.b]
  ring

theorem G₂ : P C-right C.O C.v = unit C*p.a*p.l*(1-p.o) := by
  have h : P C-right C.O C.v = span C-drop C C.O := by unfold span P drop;ring
  rw [h,m.o,m.t]
  ring

theorem G₃ : D C+B C = unit C*(1+p.a*p.o) := by
  have h : D C+B C = unit C + rise C C.π := by unfold D unit drop rise B;ring
  rw [h,m.b]
  ring

theorem G₄ : D C-P C = unit C*(1-p.a*p.l) := by
  have h : D C-P C = unit C - span C := by unfold D P unit span drop;ring
  rw [h,m.t]
  ring

theorem G₅ : D C-Q C = unit C*(1-p.a*p.l*q) := by
  have h : D C-Q C = unit C - drop C C.δ := by unfold D TwoPrices.Band.Q unit drop;ring
  rw [h,m.q,m.t]
  ring

theorem G₆ : D C-right C.O C.v = unit C*(1-p.a*p.o*p.l) := by
  have h : D C-right C.O C.v = unit C - drop C C.O := by unfold D unit drop;ring
  rw [h,m.o,m.t]
  ring

theorem outer :
    (1-p.a*p.h)*p.l < (p.l+p.o)*(1-p.o)*(1+p.a*p.o)*(1-p.a*p.l)*(1-p.a*p.l*q) := by
  have h := outer_bound C
  rw [m.e,m.t,m.G₁,m.G₂,m.G₃,m.G₄,m.G₅] at h
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (pow_pos (unit_pos C) 5)
    (pow_pos p.ap 2)) p.lp).le
  linarith only [h]

end Units

end
end SPR.N9.BothValues
