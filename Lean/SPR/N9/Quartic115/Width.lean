import SPR.N8.Bridge115.Half
import SPR.N9.TerminalDrop.Physical

/-!
# The actual even width through degree four in the two terminal orientations
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

def factor := M.lead true false / M.lead true true
def even (t : ℝ) := (M.D.W true).eval (t+M.pivot) / M.lead true true

theorem factor_pos : 0 < M.factor := div_pos (M.lead_pos _ _) (M.lead_pos _ _)
theorem factor_le : M.factor ≤ 1 := by
  rw [factor,div_le_one (M.lead_pos _ _)]
  have h := M.ok.widths true 4
  rw [Data.W,coeff_sub] at h
  exact sub_nonneg.mp h

theorem factor_fee : M.fee true * M.factor = M.fee false := by
  unfold fee factor
  rw [mul_assoc,mul_div_cancel₀ _ (M.lead_pos _ _).ne']

theorem even_pos {t : ℝ} (ht : 0 ≤ t) : 0 < M.even t :=
  div_pos (M.ok.pos _ _ (add_pos_of_nonneg_of_pos ht M.pivot_pos)) (M.lead_pos _ _)

theorem even_mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : M.even s ≤ M.even t := by
  have h : Middle.Width (M.D.W true) :=
    ⟨natDegree_sub_le_of_le (M.ok.deg _ _) (M.ok.deg _ _),M.ok.widths _,M.ok.pos _⟩
  exact div_le_div_of_nonneg_right (h.mono (add_nonneg hs M.pivot_pos.le)
    (add_le_add_left ht M.pivot)) (M.lead_pos _ _).le

theorem split_even (t : ℝ) : M.even t = (M.moved L).high t - M.factor*(M.moved L).low t := by
  have hu : (M.F true).eval (t+M.ω) = M.lead true true*(M.moved L).high t := by
    rw [M.Fplus]
    change _ = M.lead true true*((t-(M.ρ-M.ω))*(t-(M.π-M.ω))*(t-(M.γ-M.ω))*(t-(M.δ-M.ω)))
    simp only [show ∀ v : ℝ, t-(v-M.ω) = t+M.ω-v from fun _ => by ring]
  have hl : (M.F false).eval (t+M.ω) = M.lead true false*(M.moved L).low t := by
    rw [M.partF]
    change _ = M.lead true false*((t-(M.α-M.ω))*(t-(M.i-M.ω))*(t-(M.Y-M.ω))*(t-(M.O-M.ω)))
    simp only [show ∀ v : ℝ, t-(v-M.ω) = t+M.ω-v from fun _ => by ring]
  simp only [F,taylor_eval,add_assoc] at hu hl
  rw [even,Data.W,eval_sub,pivot,hu,hl,factor]
  have := M.lead_pos true true
  field_simp

end
end SPR.N9.FreePin.Layout
