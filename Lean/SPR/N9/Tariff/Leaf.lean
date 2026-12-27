import SPR.N8.Price44.Leaf

/-!
# Two nonic charges with a proposed bound on the actual slope
-/

namespace SPR.N9.Tariff

noncomputable section

open SPR.N8.Certificate.Grid
open SPR.N8.Price44
open SPR.N8.Price44.Test

/-- Positions used for the odd-width comparison. -/
def position (u : ℕ) : Fr :=
  match (u - 1) / 32 with
  | 0 => 1 / 2
  | 1 => 2 / 3
  | 2 => 1 / 4
  | _ => 3 / 4

def candidate (u : ℕ) : Fr := ⟨(u - 1)%32 + 1,32⟩

variable (c : Cell)

/-- Inequality (80), tested under the hypothesis that the slope exceeds p. -/
def square (x p : Fr) :=
  ((1 - x * p) ^ 2 : Fr).valid
    (theta c * (1 - x) * (1 - x * T c) ^ 2 * (1 + x * d c / (M c * F c)))

def charge (idx : ℕ) (p : Fr) :=
  match idx with
  | 10 => p.valid (v c)
  | 11 => (F c * H c * L c * (1 - b c) * p ^ 2 : Fr).valid
      (gain c * (1 - Z c * H c) * j c * d c)
  | _ => (H c * price c (p + (V c + T c) / 2)).valid
      (gain c * (1 + (1 - M c) * (1 / p - 1)) ^ 2)

def terminal (idx guess : ℕ) (c : Cell) :=
  match idx with
  | 5 => (I c).valid (b c)
  | 6 => (J c).valid (t c)
  | 7 => (room c).valid 0
  | 8 => (alpha c (B c)).valid 0
  | 9 => (alpha c (w₁ c)).valid 0
  | _ =>
    if guess == 0 then charge c idx 1
    else square c (position guess) (candidate guess) && charge c idx (candidate guess)

end
end SPR.N9.Tariff

