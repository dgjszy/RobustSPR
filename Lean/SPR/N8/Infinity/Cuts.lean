import SPR.N8.Infinity.Tests

/-!
# Reading the finite covers

The prefix notation has four binary symbols 0,1,2,3 for the coordinates
α,u,k,w and eight nullary symbols C,D,L,J,M,I,U,R for the tests. It is
only a notation for a finite Lean term. Every tree, whatever its shape,
satisfies the same coverage theorem if its independent checks pass.
-/

namespace SPR.N8.Infinity.Tests

open Certificate

/-- A midpoint subdivision with a test label on each terminal box. -/
inductive Tree
  | leaf (l : Label)
  | cut (i : ℕ) (left right : Tree)
  | divide (i : ℕ) (left right : Tree)

/-- Both children must pass at each cut. -/
def Tree.pass (neg : Bool) (q : Region) : Tree → Bool
  | .leaf l => good neg q l
  | .cut i x y | .divide i x y =>
    x.pass neg (child q i Span.low) && y.pass neg (child q i Span.high)

/-- Separate kernel reductions keep peak memory bounded. -/
def Tree.valid (neg : Bool) (q : Region) : Tree → Prop
  | .divide i x y =>
    x.valid neg (child q i Span.low) ∧ y.valid neg (child q i Span.high)
  | t => t.pass neg q = true

theorem Tree.sound {t : Tree} {q : Region} {neg : Bool} (ht : t.valid neg q) :
    t.pass neg q = true := by
  induction t generalizing q with
  | leaf | cut => exact ht
  | divide i x y hl hr =>
    rw [valid] at ht
    rw [pass,Bool.and_eq_true]
    exact ⟨hl ht.1,hr ht.2⟩

theorem Tree.covers {t : Tree} {q : Region} {neg : Bool} {z : Input}
    (ht : t.pass neg q = true) (hz : Inside q z) :
    ∃ l, ∀ e ∈ group neg l, 0 ≤ SPR.N6.Tail.ExprValue.value z.vec e := by
  induction t generalizing q with
  | leaf l => exact ⟨l,good_spec hz ht⟩
  | cut i x y hl hr | divide i x y hl hr =>
    rw [pass,Bool.and_eq_true] at ht
    exact (bisect hz i).elim (hl ht.1) (hr ht.2)

open Lean in
/-- Parse a fixed prefix term, ignoring display whitespace. -/
macro "cuts% " s:str : term => do
  let mut st : List (Nat × TSyntax `term) := []
  for c in s.getString.toList.reverse do
    if c.isWhitespace then continue
    if c.isDigit then
      let i := c.toNat - '0'.toNat
      if i ≥ 4 then Macro.throwError "unknown split"
      let (a,x) :: (b,y) :: tail := st | Macro.throwError "missing child"
      if a+b ≤ 24 then
        st := (a+b,← `(Tree.cut $(quote i) $x $y)) :: tail
      else
        st := (a+b,← `(Tree.divide $(quote i) $x $y)) :: tail
    else
      let l ← match c with
        | 'C' => `(Label.C)
        | 'D' => `(Label.D)
        | 'L' => `(Label.L)
        | 'J' => `(Label.J)
        | 'M' => `(Label.M)
        | 'I' => `(Label.I)
        | 'U' => `(Label.U)
        | 'R' => `(Label.R)
        | _ => Macro.throwError "unknown test"
      st := (1,← `(Tree.leaf $l)) :: st
  let [(_,t)] := st | Macro.throwError "expected one tree"
  return t

end SPR.N8.Infinity.Tests
