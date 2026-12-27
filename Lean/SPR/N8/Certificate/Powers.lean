import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Coordinates of a sparse monomial

Each exponent is one base-32 digit, from the lowest digit upwards.
The semantics uses exactly n digits. All bounds refer to this evaluation,
so computing a digit requires no side condition on the input code.
-/

namespace SPR.N8.Certificate.Sparse

def digit : ℕ → ℕ → ℕ
  | 0, k => k % 32
  | i+1, k => digit i (k/32)

/-- Set the exponent of variable i to zero. -/
def strip : ℕ → ℕ → ℕ
  | 0, k => 32 * (k/32)
  | i+1, k => k%32 + 32 * strip i (k/32)

/-- Evaluation on the first n variables. -/
noncomputable def mono : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 1
  | n+1, x, k => x 0 ^ (k%32) * mono n (fun i ↦ x (i+1)) (k/32)

def above : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, j, k => decide (j%32 ≤ k%32) && above n (j/32) (k/32)

variable {x : ℕ → ℝ} {n i : ℕ}

theorem mono_nn (hx : ∀ i, 1 ≤ x i) (n k : ℕ) : 0 ≤ mono n x k := by
  induction n generalizing k x with
  | zero => simp [mono]
  | succ n ih =>
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (hx 0)) _)
      (ih (x := fun i ↦ x (i+1)) (fun i ↦ hx (i+1)) _)

/-- Monomial dominance at inputs bounded below by one. -/
theorem mono_le (hx : ∀ i, 1 ≤ x i) {j k : ℕ} (h : above n j k = true) :
    mono n x j ≤ mono n x k := by
  induction n generalizing x j k with
  | zero => simp [mono]
  | succ n ih =>
    simp only [above,Bool.and_eq_true,decide_eq_true_eq] at h
    have ht : ∀ i, 1 ≤ (fun a ↦ x (a+1)) i := fun i ↦ hx (i+1)
    exact mul_le_mul (pow_le_pow_right₀ (hx 0) h.1) (ih ht h.2)
      (mono_nn ht _ _) (pow_nonneg (zero_le_one.trans (hx 0)) _)

/-- Separate a free variable from the remaining monomial. -/
theorem mono_update (hi : i < n) (x : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    mono n (Function.update x i z) k = z ^ digit i k * mono n x (strip i k) := by
  induction n generalizing i x k with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have h : (fun j ↦ Function.update x 0 z (j+1)) = (fun j ↦ x (j+1)) := by
        ext j
        simp
      rw [mono,h,Function.update_self,digit,strip,mono]
      simp
    | succ i =>
      have h : (fun j ↦ Function.update x (i+1) z (j+1)) =
          Function.update (fun j ↦ x (j+1)) i z := by
        ext j
        by_cases e : j = i
        · subst j
          simp
        · simp [e]
      rw [mono,h,ih (Nat.lt_of_succ_lt_succ hi),digit,strip,mono]
      simp only [Function.update_of_ne (Nat.zero_ne_add_one _), Nat.add_mul_mod_self_left,
        Nat.mod_mod,Nat.add_mul_div_left _ _ (by decide : 0 < 32),
        Nat.div_eq_of_lt (Nat.mod_lt k (by decide : 0 < 32)),zero_add]
      ring

end SPR.N8.Certificate.Sparse
