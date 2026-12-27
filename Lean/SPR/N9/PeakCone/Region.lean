import SPR.N9.Cross.Cone

/-!
# Half-open intervals and rays in the three scalar peak parameters
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

/-- The upper endpoint zero denotes the whole remaining ray. -/
structure Range where
  l : ℕ
  r : ℕ
  d : ℕ

namespace Range
variable (I : Range)
def Has (x : ℝ) := 0 < I.d ∧ (I.l : ℝ) ≤ I.d*x ∧ (I.r = 0 ∨ I.d*x < I.r)
def a (i : ℕ) : Expr := N I.l + N (if I.r = 0 then 1 else I.r) * .var i
def b (i : ℕ) : Expr :=
  if I.r = 0 then N I.d else N I.d*(N 1 + .var i : Expr)
def expr (i : ℕ) (e : Expr) := (changeAt i (I.a i) (I.b i) e).top
def pre (x : ℝ) := if I.r = 0 then I.d*x-I.l else (I.d*x-I.l)/(I.r-I.d*x)

theorem pre_pos {x : ℝ} (h : I.Has x) : 0 ≤ I.pre x := by
  rw [pre]
  split
  · exact sub_nonneg.mpr h.2.1
  · next he =>
      exact div_nonneg (sub_nonneg.mpr h.2.1) (sub_pos.mpr (h.2.2.resolve_left he)).le

theorem use_at {x y : ℕ → ℝ} {i : ℕ} {e : Expr} (h : I.Has (x i))
    (hi : y i = I.pre (x i)) (ho : ∀ j, j ≠ i → y j = x j)
    (hp : 0 ≤ value y (I.expr i e)) : 0 ≤ value x e := by
  have hd : 0 < (I.d : ℝ) := by exact_mod_cast h.1
  have hb : 0 < value y (I.b i) := by
    have := I.pre_pos h
    by_cases ht : I.r = 0
    · simpa only [b,if_pos ht,N,value] using hd
    simp only [b,if_neg ht,N,value,hi,Nat.cast_one]
    exact mul_pos hd (add_pos_of_pos_of_nonneg one_pos this)
  have he : value y (I.a i) = x i * value y (I.b i) := by
    by_cases ht : I.r = 0
    · simp [a,b,ht,value,N,hi,pre]; ring
    · have hx := sub_pos.mpr (h.2.2.resolve_left ht)
      simp only [a,b,if_neg ht,value,N,hi,pre,Nat.cast_one]
      field_simp
      ring
  unfold expr at hp
  rw [change_spec i _ _ _ _ he ho] at hp
  exact nonneg_of_mul_nonneg_left hp (pow_pos hb _)

end Range

def args (a e l : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => e
  | 2 => l
  | _ => 0

def checked (A E L : Range) (f : Expr) : Bool :=
  Radix.check 3 (L.expr 2 (E.expr 1 (A.expr 0 f)))

theorem certified {a e l : ℝ} {A E L : Range} {f : Expr}
    (h : checked A E L f) (ha : A.Has a) (he : E.Has e) (hl : L.Has l) :
    0 ≤ value (args a e l) f := by
  apply A.use_at (i := 0) (y := args (A.pre a) e l) ha rfl
    (by rintro (_|_|_|j) hj; contradiction; rfl; rfl; rfl)
  apply E.use_at (i := 1) (y := args (A.pre a) (E.pre e) l) he rfl
    (by rintro (_|_|j) hj; rfl; contradiction; cases j <;> rfl)
  apply L.use_at (i := 2) (y := args (A.pre a) (E.pre e) (L.pre l)) hl rfl
    (by rintro (_|_|_|j) hj; rfl; rfl; contradiction; rfl)
  apply Radix.sound h
  rintro (_|_|_|j)
  · exact A.pre_pos ha
  · exact E.pre_pos he
  · exact L.pre_pos hl
  · exact le_rfl

end
end SPR.N9.PeakCone
