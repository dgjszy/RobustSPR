import SPR.N8.Gram.Digits

/-!
# The mask takes the exact positive part of each signed lane
-/

namespace SPR.N8.Gram

noncomputable section

private theorem oneLane {a : ℤ} {b : ℕ} (ha : a.natAbs < 2 ^ b) :
    ∃ x r : ℕ, (x:ℤ) = a + ((2 ^ b:ℕ):ℤ) ∧ x < 2 ^ (b + 1) ∧ r ≤ 1 ∧
      x = (x &&& (2 ^ b - 1)) + 2 ^ b * r ∧ ((x &&& (r * (2 ^ b - 1)) : ℕ):ℤ) = max a 0 := by
  have hp : 0 < (2:ℕ) ^ b := by positivity
  have hx : 0 ≤ a + ((2 ^ b:ℕ):ℤ) := by omega
  let x := (a + ((2 ^ b:ℕ):ℤ)).toNat
  have he : (x:ℤ) = a + ((2 ^ b:ℕ):ℤ) := Int.toNat_of_nonneg hx
  have hu : x < 2 ^ (b + 1) := by rw [pow_succ]; omega
  rcases le_total 0 a with h|h
  · refine ⟨x, 1, he, hu, le_rfl, ?_, ?_⟩
    · rw [Nat.and_two_pow_sub_one_eq_mod, mul_one]
      have hg : x = a.toNat + 2 ^ b := by omega
      rw [hg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [one_mul, Nat.and_two_pow_sub_one_eq_mod, max_eq_left h]
      have hg : x = a.toNat + 2 ^ b := by omega
      rw [hg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rcases h.eq_or_lt with heq|hlt
    · subst a
      refine ⟨x, 1, he, hu, le_rfl, ?_, ?_⟩ <;>
        simp [show x = 2 ^ b by omega, Nat.and_two_pow_sub_one_eq_mod]
    · refine ⟨x, 0, he, hu, Nat.zero_le _, ?_, ?_⟩
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
        simp
      · simp [max_eq_right h]

private theorem lanes {b n : ℕ} (f : ℕ → ℤ) (hf : ∀ i < n, (f i).natAbs < 2 ^ b) :
    ∃ z r : ℕ, (z:ℤ) = block (2 ^ (b + 1)) n f + (ones b n * 2 ^ b : ℕ) ∧
      z = (z &&& (ones b n * (2 ^ b - 1))) + 2 ^ b * r ∧
      ((z &&& (r * (2 ^ b - 1)) : ℕ):ℤ) = block (2 ^ (b + 1)) n (fun i => max (f i) 0) := by
  induction n generalizing f with
  | zero =>
    refine ⟨0, 0, ?_⟩
    simp [block, ones]
  | succ n ih =>
    obtain ⟨a, c, ha, hb, hc, he, hi⟩ := oneLane (hf 0 (Nat.zero_lt_succ _))
    obtain ⟨z, r, hz, hr, hs⟩ := ih (fun i => f (i + 1)) (fun i h => hf _ (Nat.succ_lt_succ h))
    refine ⟨a + 2 ^ (b + 1) * z, c + 2 ^ (b + 1) * r, ?_, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_mul, ha, hz, block_succ, ones_succ]
      push_cast
      ring
    · have hp : 2 ^ b - 1 < (2:ℕ) ^ (b + 1) := by rw [pow_succ]; omega
      rw [ones_succ, add_mul, one_mul, mul_assoc, split_and hb hp]
      rw [show a + 2 ^ (b + 1) * z = (a &&& (2 ^ b - 1)) + 2 ^ b * c +
        2 ^ (b + 1) * ((z &&& (ones b n * (2 ^ b - 1))) + 2 ^ b * r) from
          congrArg₂ (· + ·) he (congrArg (2 ^ (b + 1) * ·) hr)]
      ring
    · have hp : c * (2 ^ b - 1) < (2:ℕ) ^ (b + 1) := by
        have h := Nat.mul_le_mul_right (2 ^ b - 1) hc
        rw [pow_succ]
        omega
      rw [add_mul, mul_assoc, split_and hb hp, Nat.cast_add, Nat.cast_mul, hi, hs, block_succ]

/-- The fast mask computes the evaluation of the positive coefficient part. -/
theorem clip_spec {b n : ℕ} (f : ℕ → ℤ) (hf : ∀ i < n, (f i).natAbs < 2 ^ b) :
    (clip b n (block (2 ^ (b + 1)) n f) : ℤ) =
      block (2 ^ (b + 1)) n (fun i => max (f i) 0) := by
  obtain ⟨z, r, hz, hr, hs⟩ := lanes f hf
  unfold clip
  dsimp only
  rw [← hz, Int.toNat_natCast, show z - (z &&& (ones b n * (2 ^ b - 1))) = 2 ^ b * r by omega,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact hs

end
end SPR.N8.Gram
