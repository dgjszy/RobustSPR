import SPR.N8.Certificate.Positive

/-!
# Positive parts of many signed coefficients in a single integer
-/

namespace SPR.N8.Gram

noncomputable section

/-- A little-endian block of n equal-width signed lanes. -/
def block (B n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, f i * (B:ℤ) ^ i

theorem block_succ (B n : ℕ) (f : ℕ → ℤ) :
    block B (n + 1) f = f 0 + B * block B n (fun i => f (i + 1)) := by
  rw [block, Finset.sum_range_succ', block, Finset.mul_sum, add_comm]
  simp only [pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Geometric sum of n powers of the lane base. -/
def ones (b n : ℕ) := (((1:ℕ) <<< ((b + 1) * n)) - 1) / (2 ^ (b + 1) - 1)

theorem ones_spec (b n : ℕ) :
    ones b n * (2 ^ (b + 1) - 1) + 1 = (2 ^ (b + 1)) ^ n := by
  have hp : 1 < (2:ℕ) ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  rw [ones, Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one _ _)]
  exact Nat.sub_add_cancel (by have := Nat.one_le_pow n (2 ^ (b + 1)) (by omega); omega)

theorem ones_succ (b n : ℕ) :
    ones b (n + 1) = 1 + 2 ^ (b + 1) * ones b n := by
  have hp : 1 < (2:ℕ) ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (b + 1) - 1 by omega)
  have he := ones_spec b (n + 1)
  rw [pow_succ (2 ^ (b + 1)) n, ← ones_spec] at he
  rw [add_mul, one_mul, mul_assoc]
  rw [add_mul, one_mul, mul_comm _ (2 ^ (b + 1))] at he
  omega

theorem split_and {b a c : ℕ} (ha : a < 2 ^ b) (hc : c < 2 ^ b) (u v : ℕ) :
    (a + 2 ^ b * u) &&& (c + 2 ^ b * v) = (a &&& c) + 2 ^ b * (u &&& v) := by
  let z := (a + 2 ^ b * u) &&& (c + 2 ^ b * v)
  have hh := Nat.mod_add_div z (2 ^ b)
  dsimp only [z] at hh
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc] at hh
  simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using hh.symm

/-- Add half the base to each lane. The upper bit records the sign, and
the remaining bits give the residue modulo half the base. -/
def clip (b n : ℕ) (v : ℤ) : ℕ :=
  let k := 2 ^ b
  let z := (v + (ones b n * k : ℕ)).toNat
  let lo := z &&& (ones b n * (k - 1))
  z &&& ((z - lo) / k * (k - 1))

end
end SPR.N8.Gram
