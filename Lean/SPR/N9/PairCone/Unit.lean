import SPR.N9.PairCone.Certified

/-!
# Changing the physical unit without expanding the comparison
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

def degree (l : Lane) (f : Bool) : ℕ :=
  (match l with | .base => 6 | .one => 10 | .two => 14) +
    (if f then 2 else 0)

private def atScale (c : ℝ) (n : ℕ) (x : ℝ) := c^n * x
variable (c : ℝ) (m n : ℕ) (x y : ℝ)

private theorem product :
    atScale c n x * atScale c m y = atScale c (n+m) (x*y) := by
  unfold atScale
  rw [pow_add]
  ring

private theorem power : atScale c n x ^ m = atScale c (n*m) (x^m) := by
  unfold atScale
  rw [mul_pow,pow_mul]

private theorem sum : atScale c n x + atScale c n y = atScale c n (x+y) :=
  (mul_add _ _ _).symm

private theorem diff : atScale c n x - atScale c n y = atScale c n (x-y) :=
  (mul_sub _ _ _).symm

set_option maxHeartbeats 2000000 in
private theorem expand (l : Lane) (b f : Bool) (D t w r j I : ℝ) :
    raw l b f (atScale c 1 1) (atScale c 1 D) (atScale c 1 t) (atScale c 1 w)
      (atScale c 1 r) (atScale c 1 j) (atScale c 1 I) =
      atScale c (degree l f) (raw l b f 1 D t w r j I) := by
  cases l <;> cases b <;> cases f <;>
    simp only [raw,degree,Cone.N,Nat.cast_zero,Nat.cast_one,
      Bool.false_eq_true,if_false,if_true,zero_mul,one_mul,add_zero,
      product,power,sum,diff,Nat.reduceAdd]

theorem homogeneous (l : Lane) (b f : Bool) (D t w r j I : ℝ) :
    raw l b f c (c*D) (c*t) (c*w) (c*r) (c*j) (c*I) =
      c ^ degree l f * raw l b f 1 D t w r j I := by
  simpa only [atScale,pow_one,mul_one] using expand c l b f D t w r j I

end
end SPR.N9.PairCone
