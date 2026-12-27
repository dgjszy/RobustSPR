import SPR.N8.Certificate.Orthant

/-!
# Mixed radices in arbitrary dimension

The highest index is the least significant digit. For any number of
variables the syntax supplies independent bounds on all exponents.
-/

namespace SPR.N8.Certificate.Radix

open Lean.Grind.CommRing SPR.N6.Tail
open TermEncoding ExprValue SyntaxBounds SyntaxCertificate

noncomputable def code (d : ℕ → ℕ) (m : E) : ℕ → ℕ
  | 0 => 0
  | n+1 => code d m n * (d n+1) + m n

def place (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if i = n then 1 else place d i n * (d n+1)

def count (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => count d n * (d n+1)

variable {d : ℕ → ℕ} {m k : E}

private theorem recover (hm : ∀ i, m i ≤ d i) (hk : ∀ i, k i ≤ d i) (n : ℕ)
    (h : code d m n = code d k n) : ∀ i < n, m i = k i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := Encoding4.digit_unique (Nat.succ_pos (d n))
      (Nat.lt_succ_of_le (hm n)) (Nat.lt_succ_of_le (hk n)) h
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact h₂
    · exact ih h₁ i hl

theorem recover_all {n : ℕ} (hm : ∀ i, m i ≤ d i) (hk : ∀ i, k i ≤ d i)
    (sm : m.support ⊆ Finset.range n) (sk : k.support ⊆ Finset.range n)
    (h : code d m n = code d k n) : m = k := by
  ext i
  by_cases hi : i < n
  · exact recover hm hk n h i hi
  · have he : m i = 0 := by
      by_contra hh
      exact hi (Finset.mem_range.mp (sm (Finsupp.mem_support_iff.mpr hh)))
    have hf : k i = 0 := by
      by_contra hh
      exact hi (Finset.mem_range.mp (sk (Finsupp.mem_support_iff.mpr hh)))
    rw [he,hf]

theorem sum_eq (d : ℕ → ℕ) (n : ℕ) (m : E) :
    ∑ i ∈ Finset.range n, place d i n * m i = code d m n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [Finset.sum_range_succ,code,← ih,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [place,if_neg (Finset.mem_range.mp hi).ne]
      ring
    · simp [place]

/-- Use powers of a power of two, with the bit shift computed by the kernel. -/
def point (d : ℕ → ℕ) (n b i : ℕ) : ℤ := ((1 : ℕ) <<< (b * place d i n))

theorem point_eq (d : ℕ → ℕ) (n b : ℕ) (m : E) (hm : m.support ⊆ Finset.range n) :
    m.prod (fun i j ↦ point d n b i ^ j) = ((2 ^ b : ℕ) : ℤ) ^ code d m n := by
  rw [Finsupp.prod_of_support_subset m hm (fun i j ↦ point d n b i ^ j) (by intro; simp)]
  rw [← sum_eq,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp [point,Nat.shiftLeft_eq,pow_mul]

end SPR.N8.Certificate.Radix
