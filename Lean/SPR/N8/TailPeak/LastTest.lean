import SPR.N8.TailPeak.LastPolys

/-!
# Real semantics and exact interval coverage for the last tests
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

def Range (k : Mode) (x : ℝ) :=
  match k with
  | slow => 210 ≤ x ∧ x < 280
  | wide => 174 ≤ x ∧ x < 186
  | narrow => 186 ≤ x ∧ x < 198

theorem cost_nonneg (k : Mode) {x y o : ℝ} (hx : Range k x)
    (hy : 0 ≤ y) (hy' : y < 1) (ho : 0 ≤ o) (ho' : o < 1) :
    0 ≤ cost k x y o := by
  have h : ∀ {l r : ℕ}, (l : ℝ) ≤ x → x < r →
      checked (lastBox l r) (lastExpr k) = true → 0 ≤ cost k x y o := by
    intro l r hl hr hc
    have hb : Inside (lastBox l r) ⟨x,y,o,0⟩ := by
      simp [Inside,lastBox,Span.Has,unit,hl,hr,hy,hy',ho,ho']
    cases k <;> exact checked_spec hb hc
  cases k <;> simp only [Range] at hx
  · exact h (by norm_num; exact hx.1) (by norm_num; exact hx.2) lateSlow
  · exact h (by norm_num; exact hx.1) (by norm_num; exact hx.2) lateWide
  · rcases lt_or_ge x 192 with hu|hu
    · exact h (by norm_num; exact hx.1) (by norm_num; exact hu) lateN₁
    · exact h (by norm_num; exact hu) (by norm_num; exact hx.2) lateN₂

theorem bot_pos {k : Mode} {x : ℝ} (hx : Range k x) : 0 < bot k x := by
  by_cases h : k = slow
  · subst k
    norm_num [bot,N]
    simp only [Range] at hx
    linarith
  · simp only [bot,if_neg h,N,Nat.cast_ofNat]
    cases k <;> simp only [Range] at hx
    · contradiction
    all_goals linarith

end Test

end
end SPR.N8.TailPeak
