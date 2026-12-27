import SPR.N9.Short66.Box

/-!
# The two directions in the square of the root and width ratios
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def pair (s : Zone) (z t : R) : R × R :=
  match s with
  | .seven => (N 40*t,N 63)
  | .six => ((N 1+z)*t,N 1+z+z^2)

def quadratic (s : Zone) (z t : R) :=
  let D := N 1+z
  let B := D+z^2
  let (a,b) := pair s z t
  N 10*B^2*b^2 - N 10*B*D*z*a*b - N 5*B*z^2*a^2 -
    D^2*(N 10*b^2-N (loss s)*a^2)

end

def wedge (s : Zone) (t : Bool) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let e := if t then quadratic s x (x*y) else quadratic s (x*y) x
  pad (pad e 0 48) 1 48

set_option maxHeartbeats 1100000 in
-- The two wedges meet at the quadratic zero, so neither uses an open face.
theorem wedges (s : Zone) (t : Bool) : Good (project 2 (wedge s t)) := by
  cases s <;> cases t <;> exact Radix.sound (n := 2) (by decide +kernel)

open Set

theorem wedge_nn (s : Zone) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ quadratic s x (x*y) ∧ 0 ≤ quadratic s (x*y) x := by
  let f (i : ℕ) := if i = 0 then x else y
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; split; exact hx.1; exact hy.1
  have hu (i : ℕ) (_ : i < 2) : f i ≤ 1 := by unfold f; split; exact hx.2; exact hy.2
  have h (t : Bool) := cube (n := 2) (e := wedge s t) (wedges s t) f hf hu
  have h₁ := h true
  have h₂ := h false
  simp only [wedge,pad,N,value,zero_mul,add_zero,Nat.cast_zero,Nat.cast_one,mul_one,
    Bool.false_eq_true,if_true,if_false] at h₁ h₂
  cases s <;> exact ⟨h₁,h₂⟩

end
end SPR.N9.Short66
