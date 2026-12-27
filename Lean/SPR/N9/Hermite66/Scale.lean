import SPR.N9.Hermite66.Form

/-!
# Returning to unscaled gaps
-/
namespace SPR.N9.Hermite66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

private def sc (c : ℝ) (n : ℕ) (x : ℝ) := c^n * x
variable (c : ℝ) (m n : ℕ) (x y : ℝ)

private theorem product :
    sc c n x * sc c m y = sc c (n+m) (x*y) := by
  unfold sc
  rw [pow_add]
  ring

private theorem power : sc c n x ^ m = sc c (n*m) (x^m) := by
  unfold sc
  rw [mul_pow,pow_mul]

private theorem sum : sc c n x + sc c n y = sc c n (x+y) :=
  (mul_add _ _ _).symm

private theorem diff : sc c n x - sc c n y = sc c n (x-y) :=
  (mul_sub _ _ _).symm

private theorem coeff : N m * sc c n y = sc c n (N m*y) := mul_left_comm _ _ _

private theorem negCoeff : (N 1-N m) * sc c n y =
    sc c n ((N 1-N m)*y) := mul_left_comm _ _ _

private theorem vanish : sc c n 0 = 0 := by simp [sc]

private theorem diffZ : 0 - sc c n y = sc c n (0-y) := by simp [sc]

variable (i j k : ℕ) (s t : Bool) (H a b d e : ℝ)

def mass (i j k : ℕ) := i+(1-j)+(1-k)

set_option maxHeartbeats 1500000 in
private theorem expand :
    raw i j k s t (sc c 1 H) (sc c 1 a) (sc c 1 b) (sc c 1 d) (sc c 1 e) =
      sc c (mass i j k + if t then 18 else 17) (raw i j k s t H a b d e) := by
  cases s <;> cases t <;>
    simp only [raw,jet,mass,Bool.false_eq_true,if_false,if_true,
      product,power,sum,diff,Nat.one_mul,Nat.add_assoc,Nat.reduceAdd,
      Nat.add_left_comm,Nat.add_comm,coeff,negCoeff] <;>
    simp only [N, Nat.cast_zero, zero_mul, zero_add, vanish, diffZ] <;>
    congr 1 <;> omega

theorem homogeneous :
    raw i j k s t (c*H) (c*a) (c*b) (c*d) (c*e) =
      c ^ (mass i j k + if t then 18 else 17) * raw i j k s t H a b d e := by
  simpa only [sc,pow_one] using expand c i j k s t H a b d e

end
end SPR.N9.Hermite66
