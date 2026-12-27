import SPR.N8.Samples

/-!
# Constructive comparison paths in the seven bands

Each comparison uses two anchors in a band of the corresponding parity,
and one anchor in a band of the other parity. The symmetric comparison
uses both in all bands. Insert a pair inside two anchors or a single
contact on either side of a single anchor. Every proposed path is checked
again for strict order, defined signs and the number of changes.
-/

namespace SPR.N8

namespace Test

variable (k : PhaseChart) (p q : ℕ) (t : Test)

/-- Sign bit used only after checking that a reading is defined. -/
def bit (a : Sample) : Bool := (t.read k p q a).getD false

/-- The list consists of actual positions with defined readings. -/
def readable (a : Sample) : Bool := a.valid k && (t.read k p q a).isSome

/-- Check consecutive inequalities, including each of the two possible ends. -/
def ordered (a : Sample) : List Sample → Bool
  | [] => true
  | b :: l => Sample.before k p q a b && ordered b l

/-- Count changes from the given first sign along a physical path. -/
def changes (a : Sample) : List Sample → ℕ
  | [] => 0
  | b :: l => (if t.bit k p q a = t.bit k p q b then 0 else 1) + changes b l

/-- A certificate requires strictly ordered readings, each justified, with
more changes than the available degree. -/
def excess : List Sample → Bool
  | [] => false
  | a :: l => (a :: l).all (t.readable k p q) && ordered k p q a l &&
      decide (t.budget k < t.changes k p q a l)

/-- Search the actual word for a turn of the indicated height and cell.
There is no reliance on the search finding any particular index. -/
def lookup (r : ℕ) (up : Bool) : List Sample :=
  if (t.atContact r).isSome then
    match (List.range k.rows).find? (fun i ↦ k.up i == up && k.cell p q i == r) with
    | some i => [.touch i]
    | none => []
  else []

/-- Two roots in a band, with a possible physical phase drop between them. -/
def doubleBand (j : Fin 7) : List Sample :=
  let u := quadrantOddNegative j
  let left := t.lookup k p q j true
  let right := t.lookup k p q (j.val+1) false
  let middle := if left.isEmpty || right.isEmpty then [] else left ++ right
  [.root j u] ++ middle ++ [.root j (!u)]

/-- One fixed root in a band, and the nearest eligible contacts on its two sides. -/
def singleBand (j : Fin 7) (u : Bool) : List Sample :=
  t.lookup k p q (j.val+1) false ++ [.root j u] ++ t.lookup k p q j true

/-- Read the bands in increasing order. -/
def band (j : Fin 7) : List Sample :=
  match t with
  | .even u => if j.val % 2 = 0 then t.doubleBand k p q j else t.singleBand k p q j u
  | .odd u => if j.val % 2 = 0 then t.singleBand k p q j u else t.doubleBand k p q j
  | .both => t.doubleBand k p q j

/-- Optional strict readings at zero and the tail are needed only for U. -/
def path : List Sample :=
  let inner := ([0,1,2,3,4,5,6] : List (Fin 7)).flatMap (t.band k p q)
  match t with
  | .odd _ => (if k.offset = 0 then [.zero] else []) ++ inner ++
      (if k.dropTop = 0 then [.tail] else [])
  | _ => inner

end Test

namespace PhaseChart

/-- No more than five strict comparison paths are needed for the first degree test. -/
def overDegree (k : PhaseChart) (p q : ℕ) : Bool :=
  ([.even false, .even true, .odd false, .odd true, .both] : List Test).any
    (fun t ↦ t.excess k p q (t.path k p q))

/-- Two-cut catalogue after the five degree tests. -/
def survivors (k : PhaseChart) : List (ℕ × ℕ) :=
  k.candidates.filter fun c ↦ !k.overDegree c.1 c.2

end PhaseChart
end SPR.N8
