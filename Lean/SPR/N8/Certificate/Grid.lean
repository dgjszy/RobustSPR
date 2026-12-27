import SPR.N8.Certificate.Division

/-!
# A closed cover read in preorder

In a block each low hexadecimal digit either splits an axis at its midpoint
or selects a terminal inequality. Zero is the failure state. A positive
return value proves coverage irrespective of the unused stream suffix.
-/

namespace SPR.N8.Certificate.Grid

/-- Closed interval with a shared denominator. -/
structure Span where
  a : ℕ
  b : ℕ
  d : ℕ

namespace Span

def left (i : Span) : Span := ⟨2*i.a,i.a+i.b,2*i.d⟩
def right (i : Span) : Span := ⟨i.a+i.b,2*i.b,2*i.d⟩
def lo (i : Span) : Fr := ⟨i.a,i.d⟩
def hi (i : Span) : Fr := ⟨i.b,i.d⟩
def Has (i : Span) (x : ℝ) := Lo i.lo x ∧ Hi i.hi x

theorem halves {i : Span} {x : ℝ} (h : i.Has x) : i.left.Has x ∨ i.right.Has x := by
  have ha : (i.a:ℝ) ≤ x*i.d := h.1.le
  have hb : x*i.d ≤ i.b := h.2.le
  rcases le_total (2*(x*i.d)) ((i.a:ℝ)+i.b) with he|he
  · left
    refine ⟨⟨h.1.nn,?_⟩,⟨h.2.nn,?_⟩⟩
    all_goals
      dsimp only [lo,hi,left]
      push_cast
      linarith only [he,ha]
  · right
    refine ⟨⟨h.1.nn,?_⟩,⟨h.2.nn,?_⟩⟩
    all_goals
      dsimp only [lo,hi,right]
      push_cast
      linarith only [he,hb]

end Span

abbrev Cell := ℕ → Span

def cut (i : ℕ) (f : Span → Span) (b : Cell) : Cell :=
  fun j => if j == i then f (b i) else b j

def In (x : ℕ → ℝ) (b : Cell) := ∀ i, (b i).Has (x i)

variable {x : ℕ → ℝ} {b : Cell}

theorem cover (h : In x b) (i : ℕ) : In x (cut i Span.left b) ∨ In x (cut i Span.right b) := by
  have hk (f : Span → Span) (hf : (f (b i)).Has (x i)) : In x (cut i f b) := by
    intro j
    by_cases he : j = i
    · simpa [cut,he] using hf
    · simpa [cut,he] using h j
  exact (Span.halves (h i)).imp (hk _) (hk _)

abbrev Test := ℕ → Cell → Bool

/-- The lower four bits name one of the axes or a terminal test. -/
def run (n : ℕ) (ok : Test) : ℕ → ℕ → Cell → ℕ
  | 0, _, _ => 0
  | fuel+1, code, b =>
    if code == 0 then 0
    else if code%16 < n then
      run n ok fuel (run n ok fuel (code/16) (cut (code%16) Span.left b))
        (cut (code%16) Span.right b)
    else if ok (code%16) b then code/16 else 0

variable {n : ℕ} {ok : Test}

theorem zero (n : ℕ) (ok : Test) (fuel : ℕ) (b : Cell) : run n ok fuel 0 b = 0 := by
  cases fuel <;> simp [run]

theorem sound (h : ∀ i b, In x b → ok i b = false)
    {fuel code : ℕ} (hb : In x b) : run n ok fuel code b = 0 := by
  induction fuel generalizing code b with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    split
    · rfl
    split
    · rcases cover hb (code%16) with hl|hr
      · rw [ih hl,zero]
      · exact ih hr
    · rw [h _ _ hb]
      rfl

/-- Acceptance of any finite block rules out a point satisfying all the tests. -/
theorem reject (h : ∀ i b, In x b → ok i b = false)
    {fuel code : ℕ} (hb : In x b) (hr : run n ok fuel code b = 1) : False := by
  rw [sound h hb] at hr
  contradiction

end SPR.N8.Certificate.Grid
