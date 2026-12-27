import Mathlib

/-!
# Exact arithmetic for the fixed Bernstein inputs

A finite ascending list of integers represents a polynomial. The small
arithmetic routines here commute with evaluation in any commutative ring.
They allow the sign certificate to share the original complex coefficients.
-/
namespace SPR.General.RadiusBound

/-- Ascending list of integer coefficients, with trailing zeros allowed. -/
abbrev IntPoly := List ℤ

namespace IntPoly

/-- Coefficients outside the list are zero. -/
def coeff (p : IntPoly) (j : ℕ) : ℤ := p[j]?.getD 0

/-- Horner evaluation in any commutative ring. -/
def eval {R : Type*} [CommRing R] (x : R) : IntPoly → R
  | [] => 0
  | a :: p => (a : R) + x * eval x p

/-- Coefficientwise addition. -/
def add : IntPoly → IntPoly → IntPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

/-- Multiplication by an integer scalar. -/
def scale (c : ℤ) (p : IntPoly) : IntPoly := p.map (c * ·)

/-- Multiplication by the variable. -/
def shift (p : IntPoly) : IntPoly := 0 :: p

/-- Polynomial multiplication in Horner form. -/
def mul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | a :: p, q => add (scale a q) (shift (mul p q))

/-- A nonnegative integer power. -/
def pow (p : IntPoly) : ℕ → IntPoly
  | 0 => [1]
  | n + 1 => mul p (pow p n)

/-- Compose two exact integer polynomials. -/
def comp (q : IntPoly) : IntPoly → IntPoly
  | [] => []
  | a :: p => add [a] (mul q (comp q p))

/-- Sum a finite list of polynomial terms. -/
def sum (ps : List IntPoly) : IntPoly := ps.foldr add []

@[simp] theorem eval_nil {R : Type*} [CommRing R] (x : R) : eval x [] = 0 := rfl

@[simp] theorem eval_cons {R : Type*} [CommRing R] (x : R) (a : ℤ) (p : IntPoly) :
    eval x (a::p) = a + x * eval x p := rfl

@[simp] theorem eval_single {R : Type*} [CommRing R] (x : R) (a : ℤ) :
    eval x [a] = (a : R) := by simp

@[simp] theorem eval_add {R : Type*} [CommRing R] (x : R) (p q : IntPoly) :
    eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, eval_cons, Int.cast_add, ih]; ring

@[simp] theorem eval_scale {R : Type*} [CommRing R] (x : R) (c : ℤ) (p : IntPoly) :
    eval x (scale c p) = (c : R) * eval x p := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    change (_ : R) + x * eval x (scale c p) = _
    rw [ih, Int.cast_mul, eval_cons]
    ring

@[simp] theorem eval_shift {R : Type*} [CommRing R] (x : R) (p : IntPoly) :
    eval x (shift p) = x * eval x p := by simp [shift]

@[simp] theorem eval_mul {R : Type*} [CommRing R] (x : R) (p q : IntPoly) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval_shift, ih, eval_cons]
    ring

@[simp] theorem eval_pow {R : Type*} [CommRing R] (x : R) (p : IntPoly) (n : ℕ) :
    eval x (pow p n) = eval x p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ']

@[simp] theorem eval_comp {R : Type*} [CommRing R] (x : R) (q p : IntPoly) :
    eval x (comp q p) = eval (eval x q) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [comp, ih]

@[simp] theorem eval_sum {R : Type*} [CommRing R] (x : R) (ps : List IntPoly) :
    eval x (sum ps) = (ps.map (eval x)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change eval x (add p (sum ps)) = eval x p + (ps.map (eval x)).sum
    rw [eval_add, ih]

/-- Expanding the Horner form gives the finite power basis evaluation. -/
theorem eval_eq_sum {R : Type*} [CommRing R] (x : R) (p : IntPoly) (m : ℕ)
    (hm : p.length ≤ m) :
    eval x p = ∑ j ∈ Finset.range m, (p.coeff j : R) * x ^ j := by
  induction m generalizing p with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hp]
  | succ m ih =>
    cases p with
    | nil => simp [coeff]
    | cons a p =>
      have hp : p.length ≤ m := by simpa using hm
      rw [Finset.sum_range_succ', eval_cons, ih p hp, Finset.mul_sum]
      simp only [coeff, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

end IntPoly
end SPR.General.RadiusBound
