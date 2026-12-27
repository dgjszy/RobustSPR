import Mathlib.Tactic

/-!
# Cleared numerators for the two readings of the quartic coefficient

The last two constraints must hold on both pieces of a maximum.
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

def F (a J M O z f : ℝ) :=
  let H := 1+J+2*M
  let b := f*(1+M)
  (b - 1) * (H - (65 / 64 + a) + z * (O + H - 2 * a + 1)) + b * (-O - H + 2 * (J + M) - 2 * a - 3)

def S (M z f : ℝ) := z*(f*(1+M)-1)-1

def Fs (a J M O z f t : ℝ) :=
  (1 + O) * (F a J M O z f + S M z f * (1 + J + 2 * M - O) + t * (1 + O) * (f * (1 + M) - 1))-
    2 * t * (f * (1 + M)) * O ^ 2

def Fp (a J M O z f k C : ℝ) :=
  let b := f*(1+M)
  F a J M O z f + 2 * S M z f * (1 + J + 2 * M - O) + k * ((1 + O) * (b - 1) - C * b)

def Fc (a J M O z f k C : ℝ) :=
  let b := f*(1+M)
  (2 * F a J M O z f + k * (2 * (1 + O) * (b - 1) - C * b)) * (1 + J + 2 * M - O)-
    k * O * (C * b + (1 + z) * (1 + O))

def Check (a J M O z f k t : ℝ) :=
  0 < F a J M O z f ∧ 0 < Fs a J M O z f t ∧
  0 < Fp a J M O z f k (1 + O) ∧ 0 < Fc a J M O z f k (1 + O) ∧
  0 < Fp a J M O z f k ((1 + z) * O) ∧ 0 < Fc a J M O z f k ((1 + z) * O)

end
end SPR.N8.QuarticCost
