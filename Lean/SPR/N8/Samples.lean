import SPR.N8.ContactWord

/-!
# Strict comparison samples

A band index is zero based. The two roots in a band are identified by the
physical endpoint, not by the direction of crossing. A strict comparison to
a contact uses only its own selected root or a root known to be further away.
All other coincidences remain possible.
-/

namespace SPR.N8

/-- The five comparisons T, U, L. The Boolean parameters index the actual
odd end in T and the actual even end in U. -/
inductive Test
  | even (o : Bool)
  | odd (e : Bool)
  | both
  deriving DecidableEq, Repr

/-- Positive events and the two optional endpoint readings. The tail event
will be realized by a sufficiently large finite positive coordinate. -/
inductive Sample
  | zero
  | root (band : Fin 7) (upper : Bool)
  | touch (i : ℕ)
  | tail
  deriving DecidableEq, Repr

/-- Index in the list of 21 ordered true roots, including the midpoint roots. -/
def rootIndex (j : Fin 7) (u : Bool) : Fin 21 :=
  ⟨3 * j.val + (if u = quadrantOddNegative j then 0 else 2), by split <;> omega⟩

/-- Which parity endpoint is selected by cell r in the given band? -/
def chosen (r : ℕ) (j : Fin 7) : Bool :=
  if j.val % 2 = 0 then quadrantEvenNegative r else quadrantOddNegative r

namespace Sample

variable (k : PhaseChart) (p q : ℕ)

/-- Every contact index must refer to an actual positive row. -/
def valid : Sample → Bool
  | .touch i => i < k.rows
  | _ => true

/-- The comparisons concern only certified strict inequalities. The weak
inequality on root indices is followed or preceded by a strict open-cell bound. -/
def before : Sample → Sample → Bool
  | .zero, .zero | .tail, _ | _, .zero => false
  | .zero, _ | _, .tail => true
  | .root j u, .root l v => rootIndex j u < rootIndex l v
  | .touch i, .touch l => i < l
  | .root j u, .touch i =>
    decide (j.val < k.source p q i ∧
      (j.val + 1 < k.source p q i ∨ rootIndex j u ≤ rootIndex j (chosen (k.cell p q i) j)))
  | .touch i, .root j u =>
    decide (k.source p q i ≤ j.val ∧
      (k.source p q i < j.val ∨ rootIndex j (chosen (k.cell p q i) j) ≤ rootIndex j u))

end Sample

namespace Test

/-- The degree bound after both physical losses. -/
def budget (k : PhaseChart) (t : Test) : ℕ :=
  (match t with | .even _ => 12 | .odd _ => 11 | .both => 15) - (k.offset + k.dropTop)

/-- Strict negative sign bit at a positive row. No inference about the
unselected comparison is needed. -/
def atContact (r : ℕ) : Test → Option Bool
  | .even o => if o = quadrantOddNegative r then some (!quadrantEvenNegative r) else none
  | .odd e => if e = quadrantEvenNegative r then some (!quadrantOddNegative r) else none
  | .both => some (quadrantEvenNegative r == quadrantOddNegative r)

/-- Strict negative sign bit at a true root. In an even band, T always reads
the sign of the complementary even axis. In an odd band the roles reverse. -/
def atRoot (j : Fin 7) (u : Bool) : Test → Option Bool
  | .even o =>
    if j.val % 2 = 0 then some u else if o = u then some (quadrantEvenNegative j) else none
  | .odd e =>
    if j.val % 2 = 0 then
      if e = u then some (quadrantEvenNegative j) else none
    else some u
  | .both => some (u != quadrantEvenNegative j)

/-- The partial sign table only records readings with a strict physical proof. -/
def read (k : PhaseChart) (p q : ℕ) (t : Test) : Sample → Option Bool
  | .root j u => t.atRoot j u
  | .touch i => t.atContact (k.cell p q i)
  | .zero => if k.offset = 0 then some false else none
  | .tail => match t with
    | .odd _ => if k.dropTop = 0 then some true else none
    | _ => none

end Test
end SPR.N8
