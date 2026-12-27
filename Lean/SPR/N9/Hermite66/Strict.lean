import SPR.N9.Hermite66.Width

/-!
# Strictness for a nonzero width even at the short-window boundary
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

private def expr (i : Fin 5) : Expr :=
  test i 0 0 .narrow false - Expr.var 2 * (Expr.var 1)^2

set_option maxHeartbeats 1200000 in
private theorem strictCheck (i : Fin 5) : Radix.check 4 (expr i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem strictNarrow (i : Fin 5) {x y d e : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d) (he : 0 ≤ e) :
    0 < raw i 0 0 true false (5*(1+y)+x) 2 (2*y) d e := by
  apply lt_of_lt_of_le (show 0 < d*y^2 by positivity)
  apply sub_nonneg.mp
  simp only [← Nat.cast_one (R := ℝ), ← Nat.cast_ofNat (R := ℝ)]
  apply Radix.sound (strictCheck i) (fun n => match n with
    | 0 => x
    | 1 => y
    | 2 => d
    | _ => e)
  intro n
  match n with
  | 0 => exact hx
  | 1 => exact hy.le
  | 2 => exact hd.le
  | n+3 => exact he

theorem strictBasis (i : Fin 5) (hs : 5*L.c ≤ 2*L.H) :
    0 < L.testMap true false (L.basis i 0 0) := by
  change 0 < L.residual true false _
  rw [← L.matchRaw _ _ _ (by decide) (by decide)]
  have ha := L.ap
  have hc : 0 < L.a/2 := by positivity
  have h : 5*(1+L.b/L.a) ≤ L.H/(L.a/2) := by
    field_simp
    unfold c at hs
    linarith only [hs]
  have h₁ := strictNarrow i (sub_nonneg.mpr h) (div_pos L.bp ha)
    (div_pos (sub_pos.mpr L.uv) hc) (div_pos L.up hc).le
  have h₂ := mul_pos (pow_pos hc (mass i 0 0 + if false = true then 18 else 17)) h₁
  rw [← homogeneous,add_sub_cancel,mul_div_cancel₀ _ hc.ne',
    mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',
    show L.a/2*2 = L.a by ring,show L.a/2*(2*(L.b/L.a)) = L.b by field_simp] at h₂
  exact h₂

end Window

end
end SPR.N9.Hermite66
