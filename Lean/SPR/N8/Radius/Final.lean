import SPR.N8.Radius.Upper

/-!
# The remaining bivariate polynomial on the small distance range
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

open Lean.Grind.CommRing Slope.Mixed

def poly {R : Type} [Sub R] [Add R] [Mul R] [Pow R ℕ] [NatCast R] (a e z : R) :=
  let p := a+e
  let x := a-N 4
  N 221184 * p ^ 2 - N 20 * x ^ 2 * (N 8 * a * (p - N 4) ^ 3 + N 2 * a * p ^ 3 * x + N 48 *
      p * x ^ 2) * z

theorem finalTests {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 4+x
    let e := N 12*y
    0 ≤ poly a e (N 72 - N 10 * e) ∧ 0 ≤ poly a e (N 24 - N 2 * e) := by
  let a : Expr := N 4+.var 0
  let e : Expr := N 12*.var 1
  exact ⟨sound (e := poly a e (N 72-N 10*e)) (by decide +kernel) hx hx' hy hy'
      le_rfl zero_lt_one le_rfl le_rfl,
    sound (e := poly a e (N 24-N 2*e)) (by decide +kernel) hx hx' hy hy'
      le_rfl zero_lt_one le_rfl le_rfl⟩

def cost (a p : ℝ) := 20*(a-1)^2*(2*a*(p-1)^3+2*a*p^3*(a-1)+3*p*(a-1)^2)

theorem finalBound (B : Budget P) (ha : 4 * P.A < 5) (hl : 1 < P.ℓ) :
    cost P.A P.p₀ * P.V 4 ≤ 54 * P.p₀ ^ 2 * P.ℓ := by
  have hv := finalTests (show 0 ≤ 4*P.A-4 by linarith only [P.Ap])
    (by linarith only [ha]) (show 0 ≤ P.e/3 by linarith only [P.ep])
    (by linarith only [B.small])
  have hh := zero_lt_one.trans P.Ap
  have he := sub_pos.mpr P.Ap
  have ht := sub_pos.mpr P.p₀p
  have hp := zero_lt_one.trans P.p₀p
  have hc : 0 ≤ cost P.A P.p₀ := by unfold cost; positivity
  have hh' : P.p₀ = P.A + P.e := by unfold TailPeak.Point.e; ring
  norm_num only [poly,N,Nat.cast_ofNat] at hv
  obtain ⟨z,hz,h⟩ : ∃ z, P.V 4 ≤ z*P.ℓ ∧ cost P.A P.p₀*z ≤ 54*P.p₀^2 := by
    rcases le_or_gt (8*P.e) 12 with he'|he'
    · refine ⟨18-10*P.e,?_,?_⟩
      · unfold V
        linarith only [mul_nonneg (sub_nonneg.mpr he') (sub_pos.mpr hl).le,mul_pos he P.ep]
      · rw [hh']; unfold cost; linarith only [hv.1]
    · refine ⟨6-2*P.e,?_,?_⟩
      · unfold V; linarith only [he',mul_pos he P.ep]
      · rw [hh']; unfold cost; linarith only [hv.2]
  linarith only [mul_le_mul_of_nonneg_left hz hc,mul_le_mul_of_nonneg_right h P.ℓp.le]

end
end SPR.N8.Radius
