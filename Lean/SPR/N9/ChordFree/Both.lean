import SPR.N9.ChordFree.Corner

/-!
# Two evaluations of the shifted sheets using the same weak roots
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

variable (L : Twin.Pair)
theorem leftSheet (t : ℝ) : (M.D.Q true false).eval (t+M.pivot) =
    M.fee false * (M.moved L).S t := by
  have he : (M.F false).eval (t+M.ω) = M.lead true false*(M.moved L).low t := by
    rw [M.partF]
    change _ = M.lead true false*((t-(M.α-M.ω))*(t-(M.i-M.ω))*(t-(M.Y-M.ω))*(t-(M.O-M.ω)))
    simp only [show ∀ v : ℝ, t-(v-M.ω) = t+M.ω-v from fun _ => by ring]
  rw [M.raw,M.partOdd L false,M.strong L,he,Twelve.Frame.S,mul_add (M.fee false),add_comm]
  congr 1
  change M.hi * _ * (M.lead true false * _) = M.hi * M.lead true false * _
  ac_rfl

theorem rightSheet (t : ℝ) : M.upperSheet.eval (t+M.pivot) =
    M.fee true * ((M.moved L).weak t*(M.moved L).high t +
      (M.moved L).p*(M.moved L).odd t) := by
  have he : (M.F true).eval (t+M.ω) = M.lead true true*(M.moved L).high t := by
    rw [M.Fplus]
    change _ = M.lead true true*((t-(M.ρ-M.ω))*(t-(M.π-M.ω))*(t-(M.γ-M.ω))*(t-(M.δ-M.ω)))
    simp only [show ∀ v : ℝ, t-(v-M.ω) = t+M.ω-v from fun _ => by ring]
  rw [upperSheet,M.raw,M.partOdd L true,M.strong L,he,mul_add (M.fee true),add_comm]
  congr 1
  change M.hi * _ * (M.lead true true * _) = M.hi * M.lead true true * _
  ac_rfl

end
end SPR.N9.FreePin.Layout
