import SPR.N9.Cap66.Simplex

/-!
# Restore the unscaled gain and the three nonnegative prices
-/
namespace SPR.N9.Cap66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

theorem homogeneous (d p c n v : ℝ) :
    simplex d (p*d) (c*d) (n*d) v = d^7*simplex 1 p c n v := by
  norm_num [simplex,N]
  ring

theorem raw_test {p c n v : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hn : 0 ≤ n) (hv : 0 ≤ v) (ht : v ≤ 7/6) :
    let d := 25*(1+p+c+n)
    0 ≤ simplex d (21*p) (21*c) (21*n) v := by
  let z := 6*v/7
  have hx (i : ℕ) : 0 ≤ Power66.axis z p c n i := by
    match i with
    | 0 => exact show 0 ≤ 6*v/7 by positivity
    | 1 => exact hp
    | 2 => exact hc
    | _+3 => exact hn
  have h := cube (e := compactExpr) simplex_check _ hx (by
    intro j hj
    interval_cases j
    change 6*v/7 ≤ 1
    linarith only [ht])
  unfold compactExpr at h
  rw [change_spec 0 _ _ (Power66.axis v p c n) _ _ (by
    intro i hi
    match i with
    | 0 => exact (hi rfl).elim
    | 1 | 2 | _+3 => rfl)] at h
  · have ha := nonneg_of_mul_nonneg_left h (pow_pos (by norm_num [value,N]) _)
    let d := 25*(1+p+c+n)
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < d^7 by unfold d;positivity)
    norm_num [simplexExpr,simplex,Power66.axis,value,N,d] at ha ⊢
    exact ha
  norm_num [N,value,z,Power66.axis]
  ring

theorem simple {p c n v : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hn : 0 ≤ n) (hv : 0 ≤ v) (ht : v ≤ 7/6) (hl : p+c+n < 21/25) :
    0 ≤ simplex 1 p c n v := by
  let e := 21/25-(p+c+n)
  have he : 0 < e := sub_pos.mpr hl
  let d := 25*(1+p/e+c/e+n/e)
  have hd : 0 < d := by unfold d; positivity
  have h := raw_test (div_nonneg hp he.le) (div_nonneg hc he.le) (div_nonneg hn he.le) hv ht
  have hf (x : ℝ) : 21*(x/e) = x*d := by
    unfold d
    field_simp
    unfold e
    ring
  dsimp only at h
  rw [hf,hf,hf,homogeneous] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hd 7)

end
end SPR.N9.Cap66
