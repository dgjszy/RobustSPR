import SPR.N8.Tail56.Encode
import SPR.N8.Tail56.HighRows
import SPR.N8.Tail56.LowRows

/-!
# Positivity in the original ratio variables
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

theorem positive (b : Bool) {z w k : ℝ} (hw : 0 < w) (hz : w < z) (hu : z < 1)
    (he : if b then 0 ≤ k ∧ k < 4 else w / (z - w) - z / (1 - z) ≤ k ∧ k < 3) :
    (∀ i, 0 ≤ A b z w k i) ∧ ∀ i j, 0 ≤ row b z w k
      (if b then 1 / (1 - w) else 2 / (5 * w) + w / (1 - w)) i j := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := coordinates hw hz hu
  obtain ⟨hl,hs,hf⟩ := endpoints hx hy
  cases b
  · simp only [Bool.false_eq_true,if_false,← hl] at he
    obtain ⟨t,ht,rfl⟩ := slowParam hy he.1 he.2
    simp only [Bool.false_eq_true,if_false,← hs]
    exact ⟨startLow hx hy ht,pairLow hx hy ht⟩
  · simp only [if_true] at he
    obtain ⟨t,ht,rfl⟩ := fastParam (x := x) (y := y) he.1 he.2
    simp only [if_true,← hf]
    exact ⟨startHigh hx hy ht,pairHigh hx hy ht⟩

end Price

end
end SPR.N8.Tail56
