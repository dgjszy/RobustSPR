import SPR.N8.Slope.Width

/-!
# Derivatives of the scaled factors at zero
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

private theorem plus (a : ℝ) : HasDerivAt (fun z => 1 + a * z) a 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_add (1:ℝ)

private theorem minus (a : ℝ) : HasDerivAt (fun z => 1 - a * z) (-a) 0 := by
  simpa [sub_eq_add_neg] using plus (-a)

theorem dV : HasDerivAt F.V (-F.n - F.x) 0 := by
  convert! (minus F.n).mul (minus F.x) using 1
  ring

theorem dT : HasDerivAt F.T (F.t + F.C - F.k - F.K) 0 := by
  convert! (((plus F.t).mul (plus F.C)).mul (minus F.k)).mul (minus F.K) using 1
  simp only [Pi.mul_apply]
  ring

theorem dR : HasDerivAt F.R₀ (2 * F.A + F.s) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).pow 2).const_mul F.r
  convert! ((plus F.A).pow 2).mul ((plus F.s).add hh) using 1
  norm_num

theorem dD : HasDerivAt F.D F.ν 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).pow 2
  convert! ((plus F.ν).add (h.const_mul F.β)).add
    ((h.const_mul F.d₃).mul ((hasDerivAt_id' (0:ℝ)).add_const F.h)) using 1
  norm_num

end Axis

end
end SPR.N8.Slope
