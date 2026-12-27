import SPR.N9.SecondBill.Weight

/-!
# Arithmetic with four removable monomials
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

/-- The coefficient test only sees the core. -/
structure Pack where
  w : Weight
  core : Expr

namespace Pack

instance : Mul Pack := ⟨fun a b => ⟨a.w.plus b.w,a.core * b.core⟩⟩
instance : Pow Pack ℕ := ⟨fun a n => ⟨a.w.times n,a.core^n⟩⟩
instance : NatCast Pack := ⟨fun n => ⟨⟨0,0,0,0⟩,N n⟩⟩

def adjust (a : Pack) (c : Weight) := (a.w.rest c).code * a.core

instance : Add Pack := ⟨fun a b =>
  let c := a.w.meet b.w
  ⟨c,a.adjust c + b.adjust c⟩⟩
instance : Sub Pack := ⟨fun a b =>
  let c := a.w.meet b.w
  ⟨c,a.adjust c - b.adjust c⟩⟩

variable (X : ℕ → ℝ) (a b : Pack)

def eval := a.w.factor X * value X a.core

theorem numeric (k : ℕ) : eval X (N k) = N k := by
  change Weight.factor X ⟨0,0,0,0⟩ * ↑k = (↑k : ℝ)
  simp [Weight.factor]

theorem product : eval X (a*b) = eval X a * eval X b := by
  change Weight.factor X (a.w.plus b.w) * (value X a.core * value X b.core) = _
  rw [Weight.join,eval,eval]
  ring

theorem power (k : ℕ) : eval X (a^k) = eval X a ^ k := by
  change Weight.factor X (a.w.times k) * (value X a.core)^k = _
  rw [Weight.power,eval,mul_pow]

theorem aligned (c : Weight) (h : c.plus (a.w.rest c) = a.w) :
    c.factor X * value X (a.adjust c) = eval X a := by
  change c.factor X * (value X (a.w.rest c).code * value X a.core) = _
  rw [Weight.numeric,← mul_assoc,← Weight.join,h,eval]

theorem sum : eval X (a+b) = eval X a + eval X b := by
  let c := a.w.meet b.w
  change c.factor X * (value X (a.adjust c) + value X (b.adjust c)) = _
  rw [mul_add,aligned X a c (Weight.first _ _),aligned X b c (Weight.second _ _)]

theorem diff : eval X (a-b) = eval X a - eval X b := by
  let c := a.w.meet b.w
  change c.factor X * (value X (a.adjust c) - value X (b.adjust c)) = _
  rw [mul_sub,aligned X a c (Weight.first _ _),aligned X b c (Weight.second _ _)]

theorem sound (hx : ∀ i, 0 ≤ X i) (h : Radix.check 5 a.core = true) :
    0 ≤ eval X a := mul_nonneg (Weight.pos X _ hx).le (Radix.sound h X hx)

end Pack

end
end SPR.N9.SecondBill
