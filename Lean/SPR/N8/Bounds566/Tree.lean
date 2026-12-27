import SPR.N8.Bounds566.CostPass

/-!
# Midpoint splits and static preorder trees
-/

namespace SPR.N8.Bounds566

noncomputable section

/-- Low and high halves meet at the same dyadic midpoint. -/
def mid (a b : Nat) := (a + b) / 2

namespace Cell

def left (b : Cell) : Nat → Cell
  | 0 => { b with P := mid b.p b.P }
  | 1 => { b with E := mid b.e b.E }
  | 2 => { b with U := mid b.u b.U }
  | 3 => { b with S := mid b.s b.S }
  | 4 => { b with X := mid b.x b.X }
  | 5 => { b with I := mid b.i b.I }
  | _ => { b with M := mid b.m b.M }

def right (b : Cell) : Nat → Cell
  | 0 => { b with p := mid b.p b.P }
  | 1 => { b with e := mid b.e b.E }
  | 2 => { b with u := mid b.u b.U }
  | 3 => { b with s := mid b.s b.S }
  | 4 => { b with x := mid b.x b.X }
  | 5 => { b with i := mid b.i b.I }
  | _ => { b with m := mid b.m b.M }

/-- The number of contractions is a hint and can be zero. -/
def passes : Nat → Cell → Cell
  | 0, b => b
  | k+1, b => passes k b.step

end Cell

/-- One byte per node, read from the least significant end. The high
five bits give the number of passes, the low three give the split axis
or 7 for the empty-cell comparison. Failure returns zero, success the
remaining stream. -/
def run : Nat → Nat → Cell → Nat
  | 0, _, _ => 0
  | n+1, s, b =>
    if s == 0 then 0 else
    let c := Cell.passes (s / 8 % 32) b
    let i := s % 8
    if i == 7 then
      if c.dead then s / 256 else 0
    else run n (run n (s / 256) (c.left i)) (c.right i)

/-- A real configuration will give such an invariant by fixing its
profile and varying the cell. -/
structure Invariant (R : Cell → Prop) : Prop where
  alive : ∀ {b}, R b → b.dead = false
  step : ∀ {b}, R b → R b.step
  cut : ∀ {b}, R b → ∀ j, R (b.left j) ∨ R (b.right j)

/-- No preserved configuration lies in this starting cell. -/
def Checked (b : Cell) : Prop := ∀ R, Invariant R → R b → False

variable {R : Cell → Prop} {b : Cell}

theorem Invariant.passes (h : Invariant R) (hb : R b) (k : Nat) :
    R (Cell.passes k b) := by
  induction k generalizing b with
  | zero => exact hb
  | succ k ih => exact ih (h.step hb)

theorem run_zero (n : Nat) (b : Cell) : run n 0 b = 0 := by
  cases n <;> simp [run]

theorem Invariant.zero (h : Invariant R) (hb : R b) (n s : Nat) :
    run n s b = 0 := by
  induction n generalizing b s with
  | zero => rfl
  | succ n ih =>
    rw [run]
    split
    · rfl
    dsimp only
    have hc := h.passes hb (s / 8 % 32)
    split
    · rw [h.alive hc]
      rfl
    · rcases h.cut hc (s % 8) with hl | hr
      · rw [ih hl, run_zero]
      · exact ih hr _

theorem checked {s n : Nat} (he : run n s b = 1) : Checked b := by
  intro R h hb
  rw [h.zero hb] at he
  contradiction

theorem branch (k i : Nat)
    (hl : Checked ((Cell.passes k b).left i))
    (hr : Checked ((Cell.passes k b).right i)) : Checked b := by
  intro R h hb
  exact (h.cut (h.passes hb k) i).elim (hl R h) (hr R h)

end
end SPR.N8.Bounds566
