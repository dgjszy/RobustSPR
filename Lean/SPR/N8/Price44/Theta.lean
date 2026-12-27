import SPR.N8.Price44.Rate

/-!
# Keeping the contact displacement common to both factors
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem wRatio : Hi ((e c) / (rho c * (1 + b c * e c))) (A.w / A.i) := by
  have hr := tight (eH C) (bl C)
  have hp := A.bp
  have hv := A.vp
  have hi := A.ip
  have he : A.V/(1+A.b*A.V)/A.rho = A.w/A.i := by
    unfold Model.rho
    field_simp
    linarith only [A.we]
  rw [← he]
  have hh : e c/(rho c*(1+b c*e c)) = (e c/(1+b c*e c))/rho c := by
    generalize e c = x
    generalize rho c = y
    generalize (1+b c*x:Fr) = z
    change Fr.mk (x.n*(y.d*z.d)) (x.d*(y.n*z.n)) =
      Fr.mk (x.n*z.d*y.d) (x.d*z.n*y.n)
    rw [mul_comm y.d,mul_comm y.n,← mul_assoc,← mul_assoc]
  rw [hh]
  exact hr.div (rhoL C) (zero_lt_one.trans A.rm)

theorem thetaL : Lo (theta c) A.theta := by
  have hr := (wRatio C).best ((wH C).div (il C) A.ip)
  have hf := (((il C).sub (wH C) A.wi.le).mul (l1.sub (jh C) A.j1.le)).div (jh C) A.jp
  have ht := hr.mul (h1.clip hf)
  have he : 1-A.w/A.i*(1-(A.i-A.w)*(1-A.J)/A.J) = A.theta := by
    unfold Model.theta
    have := A.ip
    have := A.jp
    field_simp
    ring
  have hh := max_le (show 0 ≤ (1:ℝ) by norm_num) (sub_le_self (1:ℝ) hf.nn)
  have hu := mul_le_of_le_one_right hr.nn hh
  have ha : A.w/A.i < 1 := (div_lt_one A.ip).mpr A.wi
  have hq := l1.sub ht (hu.trans ha.le)
  rw [← he]
  exact hq.weaken (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) hr.nn) _)

end Test

end
end SPR.N8.Price44
