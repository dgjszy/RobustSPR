import SPR.N9.Tariff.Leaf

/-!
# A preorder tree of closed coordinate domains
-/

namespace SPR.N9.Tariff

noncomputable section

open SPR.N8.Certificate.Grid
open SPR.N8.Price44
open SPR.N8.Price44.Test

/-- A split consumes four bits. A terminal uses an extra byte for
the candidate upper bound on the sum of the two slopes. -/
def read : ℕ → ℕ → Cell → ℕ
  | 0, _, _ => 0
  | fuel + 1, code, c =>
    if code == 0 then 0
    else if code%16 < 5 then
      read fuel (read fuel (code / 16) (cut (code%16) Span.left c))
        (cut (code%16) Span.right c)
    else if terminal (code%16) (code / 16%256) c then code / 4096 else 0

variable {x : ℕ → ℝ} {b : Cell}

theorem emptyCode (n : ℕ) (b : Cell) : read n 0 b = 0 := by cases n <;> simp [read]

theorem read_zero (h : ∀ i j b, In x b → terminal i j b = false)
    {fuel code : ℕ} (hb : In x b) : read fuel code b = 0 := by
  induction fuel generalizing code b with
  | zero => rfl
  | succ fuel ih =>
    rw [read]
    split
    · rfl
    split
    · rcases cover hb (code%16) with hl|hr
      · rw [ih hl,emptyCode]
      · exact ih hr
    · rw [h _ _ _ hb]
      rfl

theorem discard (h : ∀ i j b, In x b → terminal i j b = false)
    {fuel code : ℕ} (hb : In x b) (hr : read fuel code b = 1) : False := by
  rw [read_zero h hb] at hr
  contradiction


end
end SPR.N9.Tariff

