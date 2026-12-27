import SPR.N9.BothValues.Distances

/-!
# Normalize the retained lower-axis excess and the radius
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


theorem pay :
    residualF C < drop C C.O * p.paid q z := by
  have h₁ : 0 < debitF C := mul_pos (fraction_pos C) (Spos C)
  have h₂ : D C < unit C := lt_add_of_pos_right _ (Zpos C)
  have h := (lower_debit C).trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left h₂ h₁) (drop_pos C (vO C)))
  have hp : P C = span C-Z C := by unfold span P drop;ring
  have ho : right C.O C.v = drop C C.O-Z C := by unfold drop;ring
  rw [hp,m.z,m.b,m.q,m.o,m.t] at h
  have hu := unit_pos C
  have ha := p.ap
  have hx := p.op
  unfold residualF Point.paid
  rw [ho,m.o,m.z,m.t]
  field_simp
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (pow_pos hu 2) ha) (mul_pos p.lp hx)).le
  linarith only [h]

theorem available : 0 < p.paid q z :=
  pos_of_mul_pos_right ((residual_pos C).trans m.pay) (drop_pos C (vO C)).le

theorem ceiling : ceilingH C = unit C*p.a*p.K q := by
  have h : norm C = unit C*p.a*p.rad q := by
    have hs : 0 ≤ norm C := Real.sqrt_nonneg _
    have ht : 0 ≤ p.rad q := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hs (mul_nonneg (mul_pos (unit_pos C) p.ap).le ht)).mp
    have he : p.rad q ^ 2 = p.o^2+p.o^2+p.l^2*(1+q^2+q^2) := Real.sq_sqrt (by positivity)
    rw [norm_sq,m.b,m.q,m.t,mul_pow _ (p.rad q),he]
    ring
  rw [ceilingH,h,m.q,m.t,m.b,Point.K]
  ring

theorem penalty :
    unit C*(1+p.a*p.h-p.a*p.K q) < D C-weakH C := by
  have h : unit C = D C + Z C := rfl
  have ht := cap_weak C
  rw [m.e,m.ceiling] at ht
  linarith only [ht,h]

end Units

end
end SPR.N9.BothValues
