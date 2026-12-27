import Mathlib.Tactic

/-!
# Exact coefficient tests for the two root triangles

A row stores a polynomial in one new variable with the constant term first.
A sign test succeeds only if each integer in the nested rows is nonnegative.
The interpretation theorem works at every nonnegative real point.
-/

namespace SPR.N9.Triangle

class Layer (α : Type) extends Add α, Sub α, Mul α where
  lit : ℕ → α
  good : α → Bool

open Layer

instance : Layer ℤ where
  lit := Int.ofNat
  good n := decide (0 ≤ n)

noncomputable instance : Layer ℝ where
  lit n := n
  good _ := false

/-- A map preserving all operations and positive answers of the test. -/
structure Value (α : Type) [Layer α] where
  ev : α → ℝ
  lit_eq : ∀ i, ev (lit i) = i
  add_eq : ∀ a b, ev (a + b) = ev a + ev b
  sub_eq : ∀ a b, ev (a - b) = ev a - ev b
  mul_eq : ∀ a b, ev (a * b) = ev a * ev b
  positive : ∀ a, good a = true → 0 ≤ ev a

noncomputable def integer : Value ℤ where
  ev x := x
  lit_eq _ := by change ((Int.ofNat _ : ℤ) : ℝ) = _; simp
  add_eq _ _ := Int.cast_add _ _
  sub_eq _ _ := Int.cast_sub _ _
  mul_eq _ _ := Int.cast_mul _ _
  positive a h := by
    have hh : 0 ≤ a := of_decide_eq_true h
    exact_mod_cast hh

structure Row (α : Type) where
  data : List α

namespace Row

variable {α : Type} [Layer α]

def plus : List α → List α → List α
  | [], b => b
  | a, [] => a
  | a :: u, b :: v => (a + b) :: plus u v

def times (v : List α) : List α → List α
  | [] => []
  | a :: u => plus (v.map (a * ·)) (lit 0 :: times v u)

instance : Layer (Row α) where
  lit i := ⟨[lit i]⟩
  good a := a.data.all good
  add a b := ⟨plus a.data b.data⟩
  sub a b := ⟨plus a.data (b.data.map (lit 0 - ·))⟩
  mul a b := ⟨times b.data a.data⟩

def const (a : α) : Row α := ⟨[a]⟩

def indet : Row α := ⟨[lit 0,lit 1]⟩

variable (f : Value α) (x : ℝ)

noncomputable def val : List α → ℝ
  | [] => 0
  | a :: u => f.ev a + x * val u

theorem val_plus (a b : List α) : val f x (plus a b) = val f x a + val f x b := by
  induction a generalizing b with
  | nil => simp [val,plus]
  | cons a u ih =>
    cases b with
    | nil => simp [val,plus]
    | cons b v => rw [plus,val,val,val,ih,f.add_eq]; ring

theorem val_scale (a : α) (b : List α) :
    val f x (b.map (a * ·)) = f.ev a * val f x b := by
  induction b with
  | nil => simp [val]
  | cons b v ih => rw [List.map_cons,val,val,ih,f.mul_eq]; ring

theorem val_neg (b : List α) :
    val f x (b.map (lit 0 - ·)) = -val f x b := by
  induction b with
  | nil => simp [val]
  | cons b v ih => rw [List.map_cons,val,val,ih,f.sub_eq,f.lit_eq]; push_cast; ring

theorem val_times (a b : List α) : val f x (times b a) = val f x a * val f x b := by
  induction a with
  | nil => simp [times,val]
  | cons a u ih =>
    rw [times,val_plus,val_scale,val,val,f.lit_eq,ih]
    push_cast
    ring

theorem val_nonneg (hx : 0 ≤ x) (a : List α) (ha : a.all good = true) : 0 ≤ val f x a := by
  induction a with
  | nil => exact le_rfl
  | cons a u ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    exact add_nonneg (f.positive a ha.1) (mul_nonneg hx (ih ha.2))

noncomputable def insert (hx : 0 ≤ x) : Value (Row α) where
  ev a := val f x a.data
  lit_eq i := by change val f x [lit i] = _; simp [val,f.lit_eq]
  add_eq a b := val_plus f x a.data b.data
  sub_eq a b := by
    change val f x (plus a.data (b.data.map (lit 0 - ·))) = _
    rw [val_plus,val_neg,sub_eq_add_neg]
  mul_eq a b := val_times f x a.data b.data
  positive a ha := val_nonneg f x hx a.data ha

@[simp] theorem const_insert (hx : 0 ≤ x) (a : α) :
    (insert f x hx).ev (const a) = f.ev a := by
  change val f x [a] = _
  simp [val]

@[simp] theorem indet_insert (hx : 0 ≤ x) :
    (insert f x hx).ev indet = x := by
  change val f x [lit 0,lit 1] = _
  simp [val,f.lit_eq]

end Row
end SPR.N9.Triangle
