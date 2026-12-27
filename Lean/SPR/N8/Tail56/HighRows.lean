import SPR.N8.Tail56.Rows

/-!
# Fast residual, positivity on the full parameter region

Write w = x/(1+x+y), z = (x+y)/(1+x+y). The third variable
interpolates between the extreme allowable costs. Clearing the
positive denominators leaves polynomials with nonnegative coefficients.
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

variable {x y t : ℝ}

set_option maxHeartbeats 2000000 in
-- Five independent monomial inequalities.
theorem startHigh (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (i : Fin 5) :
    0 ≤ A true (last x y) (small x y) (mix true x y t) i := by
  have hs : 0 < total x y := by unfold total; positivity
  fin_cases i
  all_goals
    norm_num [A,q,last,small,mix]
    field_simp
    unfold total
    apply sub_nonneg.mp
    ring_nf
    positivity

set_option maxHeartbeats 13000000 in
-- Each ordered pair contributes one coefficient to the quadratic form.
theorem pairHigh (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (i j : Fin 5) :
    0 ≤ row true (last x y) (small x y) (mix true x y t) (slope true x y) i j := by
  have hs : 0 < total x y := by unfold total; positivity
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [row,A,B,q,last,small,mix,slope]
    field_simp
    unfold total
    apply sub_nonneg.mp
    ring_nf
    positivity

end Price

end
end SPR.N8.Tail56
