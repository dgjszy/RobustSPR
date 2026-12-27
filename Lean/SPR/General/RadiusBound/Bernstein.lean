import Mathlib

/-!
# Certified dyadic subdivision in a homogeneous Bernstein basis

The two child nets have an extra factor of two per degree, so integer
control points stay integral. The checker only tests strict positivity
at the leaves of a full binary tree.
-/
namespace SPR.General.RadiusBound.Bernstein

open scoped BigOperators

/-- Homogeneous de Casteljau evaluation with control points indexed from `i`. -/
def blend {R : Type*} [Semiring R] (a b : R) (f : ℕ → R) : ℕ → ℕ → R
  | 0, i => f i
  | n + 1, i => a * blend a b f n i + b * blend a b f n (i + 1)

theorem blend_congr {R : Type*} [Semiring R] {a b : R} {f g : ℕ → R} {n i : ℕ}
    (h : ∀ k, i ≤ k → k ≤ i + n → f k = g k) :
    blend a b f n i = blend a b g n i := by
  induction n generalizing i with
  | zero => exact h i le_rfl (by simp)
  | succ n ih =>
    simp only [blend]
    rw [ih (fun k hk hkn ↦ h k hk (by omega)),
      ih (fun k hk hkn ↦ h k (by omega) (by omega))]

theorem blend_shift {R : Type*} [Semiring R] (a b : R) (f : ℕ → R)
    (n i k : ℕ) : blend a b (fun j ↦ f (j + k)) n i = blend a b f n (i + k) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [blend, ih, Nat.add_right_comm i 1 k]

theorem blend_mul {R : Type*} [CommSemiring R] (a b c : R) (f : ℕ → R) (n i : ℕ) :
    blend a b (fun j ↦ c * f j) n i = c * blend a b f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [blend, ih]
    ring

theorem blend_add {R : Type*} [CommSemiring R] (a b : R) (f g : ℕ → R) (n i : ℕ) :
    blend a b (fun j ↦ f j + g j) n i = blend a b f n i + blend a b g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [blend, ih]
    ring

/-- Homogeneity of degree `n` in the two coordinates. -/
theorem blend_coordinates_mul {R : Type*} [CommSemiring R] (a b c : R)
    (f : ℕ → R) (n i : ℕ) :
    blend (c * a) (c * b) f n i = c ^ n * blend a b f n i := by
  induction n generalizing i with
  | zero => simp [blend]
  | succ n ih =>
    simp only [blend, ih, pow_succ]
    ring

private theorem sum_choose_head {R : Type*} [CommSemiring R] (a b : R)
    (f : ℕ → R) (n i : ℕ) :
    (∑ j ∈ Finset.range (n + 2),
      (Nat.choose (n + 1) j : R) * a ^ (n + 1 - j) * b ^ j * f (i + j)) =
      a * (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : R) * a ^ (n - j) * b ^ j * f (i + j)) +
      b * (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : R) * a ^ (n - j) * b ^ j * f (i + 1 + j)) := by
  let term (j : ℕ) :=
    (Nat.choose (n + 1) j : R) * a ^ (n + 1 - j) * b ^ j * f (i + j)
  let lo (j : ℕ) := (Nat.choose n j : R) * a ^ (n - j) * b ^ j * f (i + j)
  let hi (j : ℕ) := (Nat.choose n j : R) * a ^ (n - j) * b ^ j * f (i + 1 + j)
  change (∑ j ∈ Finset.range (n + 2), term j) = _ * (∑ j ∈ _, lo j) + _ * ∑ j ∈ _, hi j
  have ht : (∑ j ∈ Finset.range (n+2), term j) =
      (∑ j ∈ Finset.range n, term (j+1)) + term (n+1) + term 0 := by
    rw [Finset.sum_range_succ' term, Finset.sum_range_succ (f := fun j ↦ term (j+1))]
  have hLo : a*(∑ j ∈ Finset.range (n+1), lo j) =
      (∑ j ∈ Finset.range n, a*lo (j+1)) + a*lo 0 := by
    rw [Finset.mul_sum, Finset.sum_range_succ' (fun j ↦ a * lo j)]
  have hHi : b*(∑ j ∈ Finset.range (n+1), hi j) =
      (∑ j ∈ Finset.range n, b*hi j) + b*hi n := by
    rw [Finset.mul_sum, Finset.sum_range_succ]
  rw [ht, hLo, hHi]
  have hl : term 0 = a * lo 0 := by simp [term, lo, pow_succ, mul_comm, mul_left_comm]
  have hr : term (n + 1) = b * hi n := by
    simp [term, hi, pow_succ, mul_assoc, mul_comm, mul_left_comm, Nat.add_comm,
      Nat.add_left_comm]
  rw [hl, hr]
  have hmid : (∑ j ∈ Finset.range n, term (j + 1)) =
      (∑ j ∈ Finset.range n, a * lo (j + 1)) + ∑ j ∈ Finset.range n, b * hi j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    dsimp [term, lo, hi]
    rw [Nat.choose_succ_succ, Nat.cast_add,
      show n + 1 - (j + 1) = n - j by omega,
      show n - j = (n - (j + 1)) + 1 by omega, pow_succ a,
      pow_succ b, Nat.add_right_comm i 1 j]
    simp only [Nat.succ_eq_add_one, Nat.add_comm 1 j]
    ring
  rw [hmid]
  ac_rfl

/-- The binomial formula for homogeneous De Casteljau evaluation. -/
theorem blend_eq_sum {R : Type*} [CommSemiring R] (a b : R) (f : ℕ → R)
    (n i : ℕ) :
    blend a b f n i =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : R) * a ^ (n - j) * b ^ j * f (i + j) := by
  induction n generalizing i with
  | zero => simp [blend]
  | succ n ih =>
    simp only [blend, ih]
    exact (sum_choose_head a b f n i).symm

/-- A subdivision tree whose leaves cover the complete unit interval. -/
inductive Partition
  | leaf
  | split (left right : Partition)

/-- Binomially compute a whole integer row without expanding the evaluation tree. -/
def row (f : ℕ → ℤ) (n i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * f (i + j)

/-- Left control net in doubled homogeneous coordinates. -/
def left (n : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  2 ^ (n - j) * row f j 0

/-- Right control net in doubled homogeneous coordinates. -/
def right (n : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  2 ^ j * row f (n - j) j

/-- A control net is stored as a finite list. -/
def control (f : List ℤ) (j : ℕ) : ℤ := f[j]?.getD 0

/-- Materialize each new net before the next subdivision. -/
def tabulate (n : ℕ) (f : ℕ → ℤ) : List ℤ := (List.range (n+1)).map f

theorem control_tabulate {n j : ℕ} (f : ℕ → ℤ) (hj : j ≤ n) :
    control (tabulate n f) j = f j := by
  simp [control, tabulate, Nat.lt_succ_of_le hj]

/-- Check all leaf control points in exact integer arithmetic. -/
def check (n : ℕ) : Partition → List ℤ → Bool
  | .leaf, f => (List.range (n + 1)).all (fun i ↦ decide (0 < control f i))
  | .split l r, f =>
    check n l (tabulate n (left n (control f))) &&
      check n r (tabulate n (right n (control f)))

private theorem left_subdivide (f : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    blend (1-u) u (fun j ↦ 2 ^ (n-j) * blend 1 1 f j 0) n 0 =
      blend (2-u) u f n 0 := by
  induction n generalizing f with
  | zero => simp [blend]
  | succ n ih =>
    simp only [blend] at ⊢
    have hL : blend (1-u) u (fun j ↦ 2 ^ (n+1-j) * blend 1 1 f j 0) n 0 =
        2 * blend (2-u) u f n 0 := by
      rw [← ih f, ← blend_mul]
      apply blend_congr
      intro j _ hj
      rw [show n+1-j=(n-j)+1 by omega, pow_succ]
      ring
    have hR : blend (1-u) u (fun j ↦ 2 ^ (n+1-j) * blend 1 1 f j 0) n 1 =
        blend (2-u) u f n 0 + blend (2-u) u f n 1 := by
      let g (j : ℕ) := 2^(n+1-j) * blend 1 1 f j 0
      change blend (1-u) u g n (0+1) = _
      rw [← blend_shift]
      have he (j : ℕ) : g (j+1) = 2^(n-j) * blend 1 1
          (fun k ↦ f k + f (k+1)) j 0 := by
        dsimp [g]
        rw [show n+1-(j+1)=n-j by omega, blend, blend_add,
          blend_shift, one_mul, one_mul]
      simp_rw [he]
      rw [ih, blend_add, blend_shift]
    rw [hL, hR]
    ring

private theorem right_subdivide (f : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    blend (1-u) u (fun j ↦ 2 ^ j * blend 1 1 f (n-j) j) n 0 =
      blend (1-u) (1+u) f n 0 := by
  induction n generalizing f with
  | zero => simp [blend]
  | succ n ih =>
    simp only [blend] at ⊢
    have hL : blend (1-u) u (fun j ↦ 2^j * blend 1 1 f (n+1-j) j) n 0 =
        blend (1-u) (1+u) f n 0 + blend (1-u) (1+u) f n 1 := by
      rw [← blend_shift (k := 1) (i := 0), ← blend_add, ← ih]
      apply blend_congr
      intro j _ hj
      rw [show n+1-j=(n-j)+1 by omega, blend, blend_add, blend_shift, one_mul, one_mul]
    have hR : blend (1-u) u (fun j ↦ 2^j * blend 1 1 f (n+1-j) j) n 1 =
        2 * blend (1-u) (1+u) f n 1 := by
      let g (j : ℕ) := 2^j * blend 1 1 f (n+1-j) j
      change blend (1-u) u g n (0+1) = _
      rw [← blend_shift, ← blend_shift (f := f) (k := 1) (i := 0), ← ih, ← blend_mul]
      apply blend_congr
      intro j _ _
      dsimp [g]
      rw [show n+1-(j+1)=n-j by omega, blend_shift, pow_succ]
      ring
    rw [hL, hR]
    ring

private theorem cast_row (f : ℕ → ℤ) (n i : ℕ) :
    (row f n i : ℝ) = blend 1 1 (fun j ↦ (f j : ℝ)) n i := by
  rw [blend_eq_sum, row]
  push_cast
  simp

private theorem blend_pos {f : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {n i : ℕ}
    (hf : ∀ k, i ≤ k → k ≤ i + n → 0 < f k) : 0 < blend (1-u) u f n i := by
  induction n generalizing i with
  | zero => exact hf _ le_rfl (by simp)
  | succ n ih =>
    have h0 := ih (i := i) (fun k h0 h1 ↦ hf k h0 (by omega))
    have h1 := ih (i := i+1) (fun k h0 h1 ↦ hf k (by omega) (by omega))
    rw [blend]
    rcases eq_or_lt_of_le hu with he | hp
    · rw [← he, sub_zero, one_mul, zero_mul, add_zero]
      simpa only [← he, sub_zero] using h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu') h0.le) (mul_pos hp h1)

/-- An accepted integer Bernstein tree proves strict positivity on the closed interval. -/
theorem check_sound (n : ℕ) (tree : Partition) (f : List ℤ)
    (h : check n tree f = true) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 < blend (1-u) u (fun j ↦ (control f j : ℝ)) n 0 := by
  induction tree generalizing f u with
  | leaf =>
    apply blend_pos hu hu'
    intro j _ hj
    have hh := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
    exact_mod_cast of_decide_eq_true hh
  | split l r ihL ihR =>
    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp h
    by_cases hhalf : u ≤ 1/2
    · have hp := ihL _ hL (u := 2*u) (by positivity) (by linarith)
      have he := blend_congr (a := 1-2*u) (b := 2*u) (n := n) (i := 0)
        (fun j _ hj ↦ congrArg (fun z : ℤ ↦ (z : ℝ))
          (control_tabulate (left n (control f)) hj))
      simp only [Nat.zero_add] at he
      rw [he] at hp
      simp only [left, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, cast_row] at hp
      rw [left_subdivide, show (2 : ℝ)-2*u=2*(1-u) by ring, blend_coordinates_mul] at hp
      exact pos_of_mul_pos_right hp (by positivity : 0 ≤ (2 : ℝ)^n)
    · have hp := ihR _ hR (u := 2*u-1) (by linarith) (by linarith)
      have he := blend_congr (a := 1-(2*u-1)) (b := 2*u-1) (n := n) (i := 0)
        (fun j _ hj ↦ congrArg (fun z : ℤ ↦ (z : ℝ))
          (control_tabulate (right n (control f)) hj))
      simp only [Nat.zero_add] at he
      rw [he] at hp
      simp only [right, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, cast_row] at hp
      rw [right_subdivide, show 1-(2*u-1)=2*(1-u) by ring,
        show 1+(2*u-1)=2*u by ring, blend_coordinates_mul] at hp
      exact pos_of_mul_pos_right hp (by positivity : 0 ≤ (2 : ℝ)^n)

end SPR.General.RadiusBound.Bernstein
