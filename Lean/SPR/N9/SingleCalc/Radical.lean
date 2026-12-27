import SPR.N9.WindowCalc.Tile

/-!
# Dyadic bounds for a nonnegative square root

The Newton steps only supply a candidate. A comparison of natural squares
is required for either bound. No accuracy estimate for Newton's method is
needed, including at zero and at changes of initial scale.
-/

namespace SPR.N9.SingleCalc
open Dyadic

def guess (a : ℕ) :=
  if Nat.blt scale a then 2 * scale
  else if Nat.blt (scale / 16) a then scale
  else if Nat.blt (scale / 256) a then scale / 4
  else if Nat.blt (scale / 4096) a then scale / 16
  else scale / 64

def next (z x : ℕ) := (x + z / x) / 2

def estimate (a : ℕ) :=
  let z := a * scale
  let x := next z (guess a)
  let y := next z x
  next z (next z (next z y)) + 1

def rootD (a : ℕ) :=
  let z := a * scale / estimate a
  if Nat.ble (z * z) (a * scale) then z else 0

def rootU (a : ℕ) :=
  let z := estimate a
  if Nat.ble (a * scale) (z * z) then z else scale + a

theorem rad_iff (x a : ℕ) :
    val x ^ 2 ≤ val a ↔ x * x ≤ a * scale := by
  rw [val,val,div_pow,div_le_div_iff₀ (pow_pos pos _) pos]
  rw [pow_two,pow_two,← mul_assoc,mul_le_mul_iff_left₀ pos]
  norm_cast

theorem root_lower (a : ℕ) : val (rootD a) ≤ Real.sqrt (val a) := by
  unfold rootD
  dsimp only
  split
  · rename_i h
    exact (Real.le_sqrt (nn _) (nn a)).mpr ((rad_iff _ a).mpr (Nat.ble_eq.mp h))
  rw [zero]
  exact Real.sqrt_nonneg _

theorem root_upper (a : ℕ) : Real.sqrt (val a) ≤ val (rootU a) := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨nn _,?_⟩
  unfold rootU
  dsimp only
  split
  · rename_i h
    have he := Nat.ble_eq.mp h
    rw [val,val,div_pow,div_le_div_iff₀ pos (pow_pos pos _),pow_two,pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) pos.le
  rw [sum,unit]
  nlinarith only [nn a,sq_nonneg (val a)]

end SPR.N9.SingleCalc
