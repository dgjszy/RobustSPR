import SPR.N9.TerminalDrop.Face

/-!
# Recover the logarithmic derivative of the actual translated quadratic
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Fourth Filter Topology

variable {R : ℝ[X]} (h : M.Tail R) {L : Twin.Pair}
  (he : ∀ t, R.eval (t + M.pivot) = M.fee true * L.val t)
include h he

theorem top_form (t : ℝ) : M.topPrice t =
    ((t-M.a)*(t-M.b)*(t-M.y))^2*(M.fee true*L.val (t-M.ω)) := by
  have hf := he (t-M.ω)
  rw [show t-M.ω+M.pivot = t+M.zero by unfold pivot; ring] at hf
  rw [topPrice,h.reconstruction,hf]
  simp only [a,b,y,show ∀ u : ℝ, t-(u-M.zero) = t+M.zero-u from fun _ => by ring]

theorem pay_pos : 0 < L.val (M.q-M.ω) := by
  have hp := M.close_pos
  rw [M.top_form h he] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (sq_nonneg _)) (M.fee_pos _).le

def lateSlope (A : Twin.Pair) := 2*(M.q-M.ω-A.m) / A.val (M.q-M.ω)

theorem late_rate : Rate M.q M.topPrice
    (2*(1/(M.q-M.a)+1/(M.q-M.b)+1/(M.q-M.y))+M.lateSlope L) := by
  have hl : Rate M.q (fun t => L.val (t-M.ω)) (M.lateSlope L) := by
    unfold Rate lateSlope
    rw [mul_div_cancel₀ _ (M.pay_pos h he).ne']
    simpa only [mul_one] using!
      (L.deriv (M.q-M.ω)).comp (h := fun t ↦ t - M.ω) M.q ((hasDerivAt_id' M.q).sub_const M.ω)
  have h₁ := ((terminal_rate_line M.aq).mul (terminal_rate_line M.bq)).mul (terminal_rate_line M.yq)
  have hp := h₁.square.mul ((Rate.constant (M.fee true)).mul hl)
  rw [zero_add] at hp
  rw [funext (M.top_form h he)]
  exact hp

theorem late_equal :
    2*(1/(M.q-M.a)+1/(M.q-M.b)+1/(M.q-M.y))+M.lateSlope L =
      1/(M.q-M.c)+1/(M.q-M.d)+1/(M.q-M.j)+Middle.slope M.paidWidth M.q :=
  (M.late_rate h he).equal M.weak_rate M.close_min M.close_zero M.close_pos

end
end SPR.N9.FreePin.Layout
