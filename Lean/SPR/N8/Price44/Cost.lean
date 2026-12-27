import SPR.N8.Price44.Psi
import SPR.N8.Price44.Rate

/-!
# Capping the positive part in the derivative estimate
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

omit C in
theorem shortCost (A : Model) : A.m * A.psi ≤ 3 * A.m + 1 := by
  have hp : A.P ≤ 2 := by linarith only [A.Pv,A.vm,show A.t/A.J < 1 from A.vm]
  have ht : A.m*A.t/A.i ≤ 1 := by
    rw [div_le_iff₀ A.ip]
    have h : A.t*A.m = A.b*A.d := A.te
    linarith only [h,A.bi,mul_pos A.bp (sub_pos.mpr A.d1)]
  unfold Model.psi
  rw [mul_max_of_nonneg _ _ A.mp.le,mul_zero]
  refine max_le (by linarith only [A.mp]) ?_
  have he : A.m*(A.t/A.i) ≤ 1 := by rwa [← mul_div_assoc]
  linarith only [he,mul_le_mul_of_nonneg_left hp A.mp.le,mul_pos A.mp A.tp]

theorem costH {p : Fr} (hp : Hi p A.P) : Hi (cost c p) (A.m * A.psi) :=
  (((h3.mul (mh C)).add h1).weaken (mul_nonneg A.mp.le (le_max_left _ _)) (shortCost A)).best
    ((mh C).mul (psiH C hp))

theorem directH {p : Fr} (hp : Hi p A.P) :
    Hi (D c + F c * cost c p) (A.d + A.m * A.F * A.psi) := by
  rw [mul_comm A.m A.F,mul_assoc]
  exact (dh C).add ((fH C).mul (costH C hp))

end Test

end
end SPR.N8.Price44
