import SPR.N8.Certificate.Powers

/-!
# Sparse sums and restrictions to a coordinate face

On setting a variable to one, equal monomials are combined and terms
whose coefficients vanish are removed.
-/

namespace SPR.N8.Certificate.Sparse

abbrev Terms := List (ℕ × ℤ)

noncomputable def value (n : ℕ) (x : ℕ → ℝ) : Terms → ℝ
  | [] => 0
  | (k,c) :: t => c * mono n x k + value n x t

def put (k : ℕ) (c : ℤ) : Terms → Terms
  | [] => [(k,c)]
  | (j,b) :: t =>
    if k = j then
      if c + b = 0 then t else (k,c+b) :: t
    else (j,b) :: put k c t

/-- Evaluation at xᵢ = 1 as a sparse sum. -/
def face (i : ℕ) : Terms → Terms
  | [] => []
  | (k,c) :: t => put (strip i k) c (face i t)

/-- The polynomial xᵢ ∂P/∂xᵢ - m P. -/
def slope (i m : ℕ) : Terms → Terms
  | [] => []
  | (k,c) :: t =>
    if digit i k = m then slope i m t
    else (k,c*((digit i k : ℤ)-m)) :: slope i m t

variable {n i : ℕ} (x : ℕ → ℝ)

theorem put_value (k : ℕ) (c : ℤ) (t : Terms) :
    value n x (put k c t) = c * mono n x k + value n x t := by
  induction t with
  | nil => simp [put,value]
  | cons p t ih =>
    obtain ⟨j,b⟩ := p
    by_cases h : k = j
    · subst j
      by_cases he : c+b = 0
      · have hb : b = -c := by omega
        simp [put,value,hb]
      · simp only [put,if_true,if_neg he,value,Int.cast_add]
        ring
    · simp only [put,if_neg h,value,ih]
      ring

theorem face_value (hi : i < n) (t : Terms) :
    value n x (face i t) = value n (Function.update x i 1) t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨k,c⟩ := p
    rw [face,put_value,ih,value,mono_update hi,one_pow,one_mul]

theorem slope_value (i m k : ℕ) (c : ℤ) (t : Terms) :
    value n x (slope i m ((k,c) :: t)) =
      c * ((digit i k : ℝ) - m) * mono n x k + value n x (slope i m t) := by
  rw [slope]
  split
  · next h => simp [h]
  · simp [value]

end SPR.N8.Certificate.Sparse
