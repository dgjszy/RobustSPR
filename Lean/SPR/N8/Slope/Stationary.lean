import SPR.N8.Slope.Allocation
import SPR.N8.Slope.Rates
import SPR.N8.Slope.Comparison

/-!
# The derivative at the second common zero
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

open Filter Topology

theorem minimum : IsLocalMin F.diff 0 := by
  have hp : Continuous F.point := by unfold point; fun_prop
  have hz : 0 < F.point 0 := by simpa [point] using B.vpos
  have h₀ : F.diff 0 = 0 := by simp [diff,D,V,R₀,T]
  filter_upwards [hp.continuousAt.eventually (lt_mem_nhds hz)] with z h
  rw [h₀]
  apply nonneg_of_mul_nonneg_right _ F.sp
  rw [← F.identity]
  exact B.low _ h

theorem sum : F.K + F.k = M F.h F.n F.x F.β - F.i := by
  have h := F.minimum.hasDerivAt_eq_zero
    (((F.dV.pow 2).mul F.dR).sub (F.dT.mul F.dD))
  norm_num [Pi.pow_apply,V,R₀,T,D] at h
  unfold M i b
  rw [F.delta_eq]
  linarith only [h]

end Axis

end
end SPR.N8.Slope
