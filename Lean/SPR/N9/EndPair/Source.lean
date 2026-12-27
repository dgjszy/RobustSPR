import SPR.N9.EndPair.Tail

/-!
# Restore the shifted factor after taking the affine remainder
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

open SecPair PairWidth Terminal RightPair TwinFee

def amount := C.move.k * C.hi * C.κ * C.κ * C.θ

theorem paid : 0 < C.amount :=
  mul_pos (mul_pos (mul_pos (mul_pos C.move.pos C.hip) C.κp) C.κp) C.θp

def head := const C.amount * (-C.S C.l)*(-C.S C.farPole)

theorem source :
    ∃ (a : ℝ) (T : Jet), 0 < a ∧ Down T ∧ Rate C.span T (1/(2*C.P.B)) ∧
      T*C.others = const a*C.head*C.assigned := by
  obtain ⟨a,F,ha,hf,hF,ef⟩ := C.tail
  obtain ⟨G,hg,eg⟩ := C.assignment.pay
  have hm := (Down.constant C.paid).mul hg
  have hq := sub_pos.mpr C.qW
  have hp := C.span.pos
  have ht := Price.extra hF (by positivity) hm
  rw [div_eq_mul_one_div C.span.gap] at ht
  refine ⟨a,_,ha,hf.mul hm,ht,?_⟩
  calc
    _ = F*(C.remainder*(-C.S C.W)) * const C.amount * (G*jet C.span C.prior) := by
      unfold others
      ring
    _ = _ := by rw [ef,eg]; unfold head; ring

theorem other_ne (i : Bool) : val C.others i ≠ 0 := by
  rw [others,val_mul,val_mul]
  exact mul_ne_zero (mul_ne_zero (C.assignment.nonzero i) (C.rem_pos i).ne')
    ((C.span.finalFactor C.qW).pos i).ne'

end
end SPR.N9.EndPair.Chart
