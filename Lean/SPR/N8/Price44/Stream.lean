import SPR.N8.Price44.Leaf

/-!
# A midpoint cover with one byte of optional slope data per terminal
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

/-- A split consumes four bits. A terminal uses an extra byte for
the candidate upper bound on the sum of the two slopes. -/
def run : ℕ → ℕ → Cell → ℕ
  | 0, _, _ => 0
  | fuel+1, code, c =>
    if code == 0 then 0
    else if code%16 < 5 then
      run fuel (run fuel (code/16) (cut (code%16) Span.left c))
        (cut (code%16) Span.right c)
    else if ok (code%16) (code/16%256) c then code/4096 else 0

variable {x : ℕ → ℝ} {b : Cell}

theorem empty (n : ℕ) (b : Cell) : run n 0 b = 0 := by cases n <;> simp [run]

theorem sound (h : ∀ i j b, In x b → ok i j b = false)
    {fuel code : ℕ} (hb : In x b) : run fuel code b = 0 := by
  induction fuel generalizing code b with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    split
    · rfl
    split
    · rcases cover hb (code%16) with hl|hr
      · rw [ih hl,empty]
      · exact ih hr
    · rw [h _ _ _ hb]
      rfl

theorem reject (h : ∀ i j b, In x b → ok i j b = false)
    {fuel code : ℕ} (hb : In x b) (hr : run fuel code b = 1) : False := by
  rw [sound h hb] at hr
  contradiction

end Test

end
end SPR.N8.Price44
