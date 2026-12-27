import SPR.N8.Certificate.Sparse

/-!
# Termwise comparisons on the translated orthant

Use each positive coefficient at most once. A coefficient may be split
among several lower monomials. The proof checks the remaining balance
after every subtraction.
-/

namespace SPR.N8.Certificate.Sparse

/-- A payment from exponent j to exponent k uses only comparable monomials. -/
def portion (n k j : ℕ) (c b : ℤ) :=
  if above n k j then max 0 (min b c) else 0

def pay (n k : ℕ) (c : ℤ) : Terms → Option Terms
  | [] => if c = 0 then some [] else none
  | (j,b) :: t =>
    let d := portion n k j c b
    (pay n k (c-d) t).map fun q ↦ (j,b-d) :: q

variable {n k j : ℕ} {x : ℕ → ℝ}

theorem portion_le (hx : ∀ i, 1 ≤ x i) (c b : ℤ) :
    (portion n k j c b : ℝ) * mono n x k ≤ (portion n k j c b : ℝ) * mono n x j := by
  unfold portion
  split
  · next h =>
      exact mul_le_mul_of_nonneg_left (mono_le hx h) (by exact_mod_cast le_max_left _ _)
  · simp

theorem pay_le (hx : ∀ i, 1 ≤ x i) {c : ℤ} {p q : Terms} (h : pay n k c p = some q) :
    value n x q + c * mono n x k ≤ value n x p := by
  induction p generalizing c q with
  | nil =>
    simp only [pay] at h
    split at h
    · next hc =>
        cases h
        simp [hc]
    · contradiction
  | cons a t ih =>
    obtain ⟨j,b⟩ := a
    simp only [pay,Option.map_eq_some_iff] at h
    obtain ⟨r,hr,rfl⟩ := h
    have hh := ih hr
    simp only [value,Int.cast_sub] at hh ⊢
    linarith only [hh,portion_le (n := n) (k := k) (j := j) hx c b]

/-- Match every negative demand in sequence, retaining all unused coefficients. -/
def cover (n : ℕ) (p : Terms) : Terms → Bool
  | [] => p.all fun a ↦ decide (0 ≤ a.2)
  | (k,c) :: t =>
    match pay n k (-c) p with
    | some q => cover n q t
    | none => false

theorem cover_nn (hx : ∀ i, 1 ≤ x i) {p t : Terms} (h : cover n p t = true) :
    0 ≤ value n x p + value n x t := by
  induction t generalizing p with
  | nil =>
    rw [value,add_zero]
    simp only [cover,List.all_eq_true,decide_eq_true_eq] at h
    induction p with
    | nil => exact le_rfl
    | cons a t ih =>
      obtain ⟨j,b⟩ := a
      have hb : 0 ≤ b := h (j,b) List.mem_cons_self
      exact add_nonneg (mul_nonneg (by exact_mod_cast hb) (mono_nn hx _ _))
        (ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
  | cons a t ih =>
    obtain ⟨j,b⟩ := a
    rw [cover] at h
    split at h
    · next q eq =>
        have hp := pay_le hx eq
        rw [Int.cast_neg] at hp
        rw [value]
        linarith only [ih h,hp]
    · contradiction

end SPR.N8.Certificate.Sparse
