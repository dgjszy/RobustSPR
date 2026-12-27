import SPR.N9.Minor.Tests

/-!
# Reading a static weighted table over the reals
-/

namespace SPR.N9.Minor

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

section

variable (v : ℕ → ℝ) (x y z e : Expr)

theorem evAdd (p q : Expr) : value v (p + q) = value v p + value v q := rfl
theorem evMul (p q : Expr) : value v (p * q) = value v p * value v q := rfl
theorem evSub (p q : Expr) : value v (p - q) = value v p - value v q := rfl
theorem evPow (p : Expr) (n : ℕ) : value v (p ^ n) = value v p ^ n := rfl
theorem evN (n : ℕ) : value v (N n) = (N n : ℝ) := rfl

theorem evWeight (p : Weight) :
    value v (weight x y z e p) = weight (value v x) (value v y) (value v z) (value v e) p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a; rw [weight,weight,evAdd,ih]; rfl

theorem evSum (j : ℕ) : value v (sumPow x j) = sumPow (value v x) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [sumPow,sumPow,evAdd,ih,evPow]

theorem evIf (p : Prop) [Decidable p] (a b : Expr) :
    value v (if p then a else b) = if p then value v a else value v b := by
  split <;> rfl

theorem evRow (i j : ℕ) (w : ℕ → Expr) :
    value v (row i j x y z e w) =
      row i j (value v x) (value v y) (value v z) (value v e) (fun t ↦ value v (w t)) := by
  simp only [row,sqRate,extra,fee,edge,price,rate,evN,evAdd,evSub,evMul,evPow,evSum,evIf]

theorem evRaw (s t i j : ℕ) :
    value v (raw s t i j x y z e) =
      raw s t i j (value v x) (value v y) (value v z) (value v e) := by
  simp only [raw,mix,read,dens,grad,evN,evAdd,evSub,evMul,evPow]

theorem evResidual (s t m i j l : ℕ) (w : ℕ → Expr) :
    value v (residual s t m i j l x y z e w) =
      residual s t m i j l (value v x) (value v y) (value v z) (value v e)
        (fun n ↦ value v (w n)) := by
  simp only [residual,tracePair,pair,evN,evAdd,evSub,evMul,evRow,evRaw,evIf]
end

end
end SPR.N9.Minor

