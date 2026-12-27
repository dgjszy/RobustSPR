import SPR.N9.Slant.Cost
import SPR.N9.Slant.Rates

/-!
# The derivative equality at the actual central mark
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)

open Filter Topology

theorem minimum : IsLocalMin F.diff 0 := by
  have hp : Continuous F.point := by unfold point; fun_prop
  have hz : 0 < F.point 0 := by simpa [point] using B.vpos
  have h₀ : F.diff 0 = 0 := by simp [diff,D,V,R₀,T₀]
  filter_upwards [hp.continuousAt.eventually (lt_mem_nhds hz)] with z h
  rw [h₀]
  apply nonneg_of_mul_nonneg_right _ F.sp
  rw [← F.identity]
  exact B.low _ h

theorem sum : F.K + F.k = M F.h F.n F.x F.β - F.i := by
  have h := F.minimum.hasDerivAt_eq_zero
    (((F.dV.pow 2).mul F.dR).sub (F.dT.mul F.dD))
  norm_num [Pi.pow_apply,V,R₀,T₀,D] at h
  unfold M i b
  rw [F.delta_eq]
  linarith only [h]

end Axis

end
end SPR.N9.Slant

