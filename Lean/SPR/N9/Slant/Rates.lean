import SPR.N9.Slant.Comparison

/-!
# Differentiating the uncut polynomial at the common central node
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)

private theorem plus (a : ℝ) : HasDerivAt (fun z => 1 + a * z) a 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_add (1:ℝ)

private theorem minus (a : ℝ) : HasDerivAt (fun z => 1 - a * z) (-a) 0 := by
  simpa [sub_eq_add_neg] using plus (-a)

theorem dV : HasDerivAt F.V (-F.n - F.x) 0 := by
  convert! (minus F.n).mul (minus F.x) using 1
  ring

theorem dT : HasDerivAt F.T₀ (F.C - F.k - F.K) 0 := by
  convert! ((plus F.C).mul (minus F.k)).mul (minus F.K) using 1
  simp only [Pi.mul_apply]
  ring

theorem dR : HasDerivAt F.R₀ (2 * F.A + F.s) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).pow 2).const_mul F.r
  convert! ((plus F.A).pow 2).mul ((plus F.s).add hh) using 1
  norm_num

theorem dD : HasDerivAt F.D (F.t + F.ν) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).pow 2
  have g := (hasDerivAt_id' (0:ℝ)).add_const F.h
  have d := ((plus F.ν).add (h.const_mul F.β)).add ((h.const_mul F.d₃).mul g)
  convert! ((plus F.t).mul d).sub ((h.const_mul F.d₀).mul g) using 1
  norm_num

end Axis

end
end SPR.N9.Slant

