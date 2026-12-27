import SPR.N9.Test667.Cell

/-!
# Kernel evaluation of a finite dyadic covering

Each base-eight digit chooses a bisected coordinate, or ends a branch
with an exact comparison. The base case cannot certify anything.
-/
namespace SPR.N9.Test667

namespace Cell
def mid (x y : Nat) := (x+y)/2

def low (c : Cell) : Nat → Cell
  | 0 => {c with T := mid c.t c.T}
  | 1 => {c with I := mid c.i c.I}
  | 2 => {c with E := mid c.e c.E}
  | 3 => {c with A := mid c.a c.A}
  | _ => {c with B := mid c.b c.B}

def highHalf (c : Cell) : Nat → Cell
  | 0 => {c with t := mid c.t c.T}
  | 1 => {c with i := mid c.i c.I}
  | 2 => {c with e := mid c.e c.E}
  | 3 => {c with a := mid c.a c.A}
  | _ => {c with b := mid c.b c.B}
end Cell

def run : Nat → Nat → Cell → Nat
  | 0, _, _ => 0
  | d+1, s, c =>
    if s == 0 then 0 else
    let j := s % 8
    if j == 5 then
      if c.dead then s / 8 else 0
    else run d (run d (s / 8) (c.low j)) (c.highHalf j)

structure Invariant (R : Cell → Prop) : Prop where
  live : ∀ {c}, R c → c.dead = false
  split : ∀ {c}, R c → ∀ j, R (c.low j) ∨ R (c.highHalf j)

def Empty (c : Cell) : Prop := ∀ R, Invariant R → R c → False

theorem split {c : Cell} (j : Nat) (a : Empty (c.low j)) (b : Empty (c.highHalf j)) :
    Empty c := by
  intro R h hr
  exact (h.split hr j).elim (a R h) (b R h)

theorem run_zero (d : Nat) (c : Cell) : run d 0 c = 0 := by
  cases d <;> simp [run]

theorem impossible {R : Cell → Prop} (h : Invariant R) {c : Cell} (hc : R c)
    (d s : Nat) : run d s c = 0 := by
  induction d generalizing c s with
  | zero => rfl
  | succ d ih =>
    rw [run]
    split
    · rfl
    dsimp only
    split
    · simp [h.live hc]
    rcases h.split hc (s%8) with hv|hv
    · rw [ih hv,run_zero]
    exact ih hv _

theorem cover {c : Cell} (d s : Nat) (he : run d s c = 1) : Empty c := by
  intro R h hc
  have ht := impossible h hc d s
  rw [ht] at he
  contradiction
end SPR.N9.Test667
