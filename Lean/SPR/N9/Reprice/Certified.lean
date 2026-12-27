import SPR.N9.Reprice.Simple
import SPR.N9.Reprice.Left
import SPR.N9.Reprice.Right

/-!
# All six displaced comparisons in the physical unit
-/
namespace SPR.N9.Reprice
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone
open PairCone

theorem good (l : Lane) (b : Bool) : Split.Good (cone l b) := by
  cases l with
  | base => exact check_base _
  | one => exact check_one _
  | two =>
    cases b
    · exact twoLeft
    · exact twoRight

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
-- Transport the certified expression at six nonnegative coordinates.
theorem normalized (l : Lane) (b : Bool) {D t w r j I : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ t) (hw : 0 ≤ w) (hr : 0 ≤ r) (hj : 0 ≤ j) (hi : 0 ≤ I)
    (hs : 2*(r+j) < 1+2*(t+w)) :
    0 ≤ raw l b 1 D t w r j I := by
  have he := transport (good l b) hd ht hw hr hj hi hs
  rw [← Nat.cast_one (R := ℝ)]
  cases b <;> cases l <;> exact he

def degree : Lane → ℕ
  | .base => 9
  | .one => 10
  | .two => 14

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
-- Record the degree of each subexpression before distributing products.
private theorem expand (l : Lane) (b : Bool) (D t w r j I : ℝ) :
    raw l b (atScale c 1 1) (atScale c 1 D) (atScale c 1 t) (atScale c 1 w)
      (atScale c 1 r) (atScale c 1 j) (atScale c 1 I) =
      atScale c (degree l) (raw l b 1 D t w r j I) := by
  cases l <;> cases b <;> 
    simp only [raw,degree,
      Bool.false_eq_true,if_false,if_true,
      product,power,sum,diff,Nat.reduceAdd]

theorem homogeneous (l : Lane) (b : Bool) (D t w r j I : ℝ) :
    raw l b c (c*D) (c*t) (c*w) (c*r) (c*j) (c*I) =
      c ^ degree l * raw l b 1 D t w r j I := by
  simpa only [atScale,pow_one,mul_one] using expand c l b D t w r j I

theorem checked (P : Gaps) (l : Lane) (b : Bool) {I : ℝ} (hi : 0 ≤ I) :
    0 ≤ raw l b P.c P.D P.t P.w P.r P.j I := by
  have hc := P.cp
  have h := normalized l b (div_pos P.Dp hc).le (div_pos P.tp hc).le
    (div_pos P.wp hc).le (div_pos P.rp hc).le (div_pos P.jp hc).le (div_nonneg hi hc.le)
    (by field_simp; linarith only [P.cap])
  have he := mul_nonneg (pow_pos hc (degree l)).le h
  rwa [← homogeneous,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',
    mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'] at he

end
end SPR.N9.Reprice
