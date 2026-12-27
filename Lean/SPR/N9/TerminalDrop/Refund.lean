import SPR.N9.TerminalDrop.Match

/-!
# A strict lower bound at the weak third root with the quartic refund retained
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Fourth Filter Topology

def refund :=
  2*(1/(M.q-M.a)+1/(M.q-M.b)-2*(1/M.q)) +
  (1/(M.q-M.y)-1/(M.q-M.d)) + (1/(M.q-M.y)-1/(M.q-M.c))

theorem refund_pos : 0 < M.refund := by
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr M.aq) (sub_lt_self M.q M.ap)
  have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr M.bq) (sub_lt_self M.q M.bp)
  have h₃ := one_div_lt_one_div_of_lt (sub_pos.mpr M.yq) (sub_lt_sub_left M.dy M.q)
  have h₄ := one_div_lt_one_div_of_lt (sub_pos.mpr M.yq)
    (sub_lt_sub_left (M.cd.trans M.dy) M.q)
  unfold refund
  linarith only [h₁,h₂,h₃,h₄]

variable {R : ℝ[X]} (h : M.Tail R) {L : Twin.Pair}
  (he : ∀ t, R.eval (t + M.pivot) = M.fee true * L.val t)
include h he

theorem late_less : M.lateSlope L + M.refund ≤ 1/(M.q-M.j) := by
  have h₁ := M.upper_charge
  rw [show 4/M.q = 4*(1/M.q) by ring] at h₁
  unfold refund
  linarith only [h₁,M.late_equal h he]

theorem late_lower :
    (M.q-M.j)^2 + (M.q-M.j)*M.refund*L.val (M.q-M.ω) ≤ L.val (M.j-M.ω) := by
  have hh := M.late_less h he
  have hp := M.pay_pos h he
  have hj := sub_pos.mpr M.jq
  have hn := (le_div_iff₀ hj).mp hh
  replace hn := mul_le_mul_of_nonneg_right hn hp.le
  rw [add_mul,mul_comm (M.lateSlope L),add_mul,mul_assoc _ (M.lateSlope L),lateSlope,
    div_mul_cancel₀ _ hp.ne'] at hn
  unfold Twin.Pair.val Twin.quad at hn ⊢
  linarith only [hn]

end
end SPR.N9.FreePin.Layout
