import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# The five nonic charts on one common ten-node support

Slots are never renumbered. Where an endpoint occurs, its padding cell
is 1 at the left and 7 at the right. It contributes no finite contact.
The positive chart has three extra increments after the forced steps.
The other four charts all have two.
-/

namespace SPR.N9

/-- The first two charts have two nonvanishing end coefficients.
The last three have some active endpoint and begin with negative scale
when indexed on the ten compact nodes. -/
inductive Chart
  | positive
  | negative
  | origin
  | infinity
  | both
  deriving DecidableEq, Repr

namespace Chart

def zero : Chart → Bool
  | origin | both => true
  | _ => false

def top : Chart → Bool
  | infinity | both => true
  | _ => false

/-- Exactly the positive finite slots. -/
def live (k : Chart) (i : ℕ) : Bool :=
  (!k.zero || i != 0) && (!k.top || i != 9)

/-- True denotes positive contact height. -/
def up (k : Chart) (i : ℕ) : Bool := (k == positive) == (i % 2 == 0)

def base (k : Chart) (i : ℕ) : ℕ :=
  if k = positive then (i + 1) / 2 else 1 + i / 2

def allowance (k : Chart) : ℕ := if k = positive then 3 else 2

/-- Coincident cuts are allowed. An unused cut has value ten. -/
def cell (k : Chart) (p q r i : ℕ) : ℕ :=
  k.base i + (if p ≤ i then 1 else 0) + (if q ≤ i then 1 else 0) +
    (if r ≤ i then 1 else 0)

/-- Conditions before the polynomial comparisons, including both kinds of padding. -/
def Legal (k : Chart) (p q r : ℕ) : Prop :=
  p ≤ q ∧ q ≤ r ∧ r ≤ 10 ∧ (k ≠ positive → r = 10) ∧
    (k.zero → 0 < p) ∧ (k.top → q < 10)

instance (k : Chart) (p q r : ℕ) : Decidable (k.Legal p q r) := by
  unfold Legal
  infer_instance

/-- The only input required to obtain the three cuts. -/
structure Ordered (k : Chart) (f : Fin 10 → ℕ) : Prop where
  mono : Monotone f
  step : ∀ i j : Fin 10, j.val = i.val + 1 → k.up i → f i < f j
  first : k.base 0 ≤ f 0
  last : f 9 ≤ k.base 9 + k.allowance
  left : k.zero → f 0 = 1
  right : k.top → f 9 = 7

theorem up_step (k : Chart) (i : ℕ) : k.up (i + 1) = !k.up i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have he : (i + 1) % 2 = 1 := by omega
    cases k <;> simp [up,h,he]
  · have he : (i + 1) % 2 = 0 := by omega
    cases k <;> simp [up,h,he]

theorem base_step (k : Chart) (i : ℕ) :
    k.base (i + 1) = k.base i + if k.up i then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    cases k <;> simp [up,base,h] <;> omega

namespace Ordered

variable {k : Chart} {f : Fin 10 → ℕ} (h : k.Ordered f)

include h

theorem increases {i j : Fin 10} (hij : i ≤ j) :
    f i + k.base j ≤ f j + k.base i := by
  let g (u : Fin 10) := (f u : ℤ) - (k.base u : ℤ)
  have hstep (a b : Fin 10) (hab : b.val = a.val + 1) : g a ≤ g b := by
    have hm := h.mono (show a ≤ b by omega)
    have hs := h.step a b hab
    dsimp only [g]
    rw [hab,base_step]
    split
    · next hu => have := hs hu; omega
    · omega
  have hg : Monotone g := Fin.monotone_iff_le_succ.mpr (fun i ↦ hstep _ _ rfl)
  have ht := hg hij
  dsimp only [g] at ht
  omega

theorem bounds (i : Fin 10) :
    k.base i ≤ f i ∧ f i ≤ k.base i + k.allowance := by
  have h₀ := h.increases (Fin.zero_le i)
  have h₁ := h.increases (show i ≤ 9 by omega)
  change f 0 + k.base i ≤ f i + k.base 0 at h₀
  change f i + k.base 9 ≤ f 9 + k.base i at h₁
  have := h.first
  have := h.last
  omega

end Ordered

end Chart
end SPR.N9

