import SPR.N9.ChordFree.Translate

/-!
# Matching both readings without renormalizing the endpoints separately
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

def pivot := M.ω + M.zero

theorem pivot_pos : 0 < M.pivot := add_pos M.origin M.pos

theorem raw (u : Bool) (t : ℝ) :
    (M.D.Q true u).eval (t+M.pivot) =
      M.Vw.eval (t+M.ω) * (M.H true).eval (t+M.ω) +
      M.Xw.eval (t+M.ω) * (M.F u).eval (t+M.ω) := by
  simp only [Data.Q,eval_add,eval_mul,Vw,Xw,H,F,taylor_eval,pivot,add_assoc]

theorem partF (t : ℝ) :
    (M.F false).eval t = M.lead true false*((t-M.α)*(t-M.i)*(t-M.Y)*(t-M.O)) := by
  rw [F,taylor_eval,M.ok.edge_eval]
  unfold lead α i Y O
  ring

variable (L : Twin.Pair)

theorem partOdd (u : Bool) (t : ℝ) :
    M.Vw.eval (t+M.ω) * (M.H true).eval (t+M.ω) =
      M.fee u * (M.odds u * (M.moved L).odd t) := by
  rw [M.toFrame.low,M.Hminus,← mul_assoc (M.fee u),odds,mul_div_cancel₀ _ (M.fee_pos u).ne']
  change _ = _ * (t * (t-(M.c-M.ω))*(t-(M.d-M.ω))*(t-(M.j-M.ω))*
    (t-(M.η-M.ω))*(t-(M.k-M.ω))*(t-(M.n-M.ω)))
  simp only [add_sub_cancel_right,show ∀ v : ℝ, t-(v-M.ω) = t+M.ω-v from fun _ => by ring]
  ac_rfl

theorem strong (t : ℝ) :
    M.Xw.eval (t+M.ω) = M.hi*(M.moved L).weak t := by
  rw [M.toFrame.high]
  change _ = M.hi*((t-(M.r-M.ω))*(t-(M.s-M.ω))*(t-(M.h-M.ω))*(t-(M.l-M.ω)))
  simp only [show ∀ v : ℝ, t-(v-M.ω) = t+M.ω-v from fun _ => by ring]

end
end SPR.N9.FreePin.Layout
