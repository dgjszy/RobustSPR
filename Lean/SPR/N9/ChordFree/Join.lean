import SPR.N9.ChordFree.Peel

/-!
# The same quadratic as in the terminal secant bounds
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem first_live (L : Twin.Pair) :
    (M.moved L).S (M.z-M.ω) = 0 ∧ (M.moved L).S (M.x-M.ω) = 0 := by
  have e (t : ℝ) : t-M.zero-M.ω+M.pivot = t := by unfold pivot; ring
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left (M.fee_pos false).ne'
    rw [← M.leftSheet,z,e]
    exact M.first.zero _ _ (by decide) (by decide)
  apply (mul_eq_zero.mp ?_).resolve_left (M.fee_pos false).ne'
  rw [← M.leftSheet,x,e]
  exact M.five.zero _ _ (by decide) (by decide)

namespace Tail
variable {M} {R : ℝ[X]} (h : M.Tail R)
include h

theorem compare :
    ∃ L : Twin.Pair, (M.moved L).Live ∧
      ∀ t, R.eval (t+M.pivot) = M.fee true*L.val t := by
  obtain ⟨L,hl⟩ := h.split
  obtain ⟨h₁,h₂⟩ := M.first_live L
  refine ⟨L,⟨?_,h₁,h₂,.inr rfl⟩,hl⟩
  intro t
  apply mul_left_cancel₀ (M.fee_pos true).ne'
  rw [← M.rightSheet L,h.reconstruction,hl]
  change M.fee true * (L.val t*(t-(M.a-M.ω))^2*(t-(M.b-M.ω))^2*(t-(M.y-M.ω))^2) = _
  have e (u : ℝ) : t+M.pivot-u = t-(u-M.zero-M.ω) := by unfold pivot; ring
  rw [e,e,e]
  unfold a b y
  simp only [mul_pow,mul_comm,mul_left_comm,mul_assoc]
end Tail

end
end SPR.N9.FreePin.Layout
