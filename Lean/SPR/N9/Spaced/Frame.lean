import SPR.N9.Spaced.Axis
import SPR.N8.TailPeak.Distances

/-!
# Recovering the full tail frame from the original marks
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)

namespace Axis

variable {B : Data} (F : Axis B)


def frame : TailPeak.Frame := by
  have w := F.actual.recenter F.ρ F.re
  refine ⟨F.A,F.L,F.D,F.E,B.γ,B.δ,B.gp,B.dp,w.2,w.1,
    add_lt_add_left F.actual.jm _,?_,?_,?_,?_⟩
  · intro t ht
    rw [F.transferred,F.X]
    exact F.actual.one _ (by linarith only [ht,F.re])
  · intro t ht
    rw [F.transferred,F.T,F.X]
    exact F.actual.two _ (by linarith only [ht,F.re])
  · rw [F.transferred,F.T,F.X,show F.A.m - F.ρ = B.m from add_sub_cancel_right _ _]
    exact F.actual.hit
  · rw [F.transferred,F.T,F.X,show F.A.p - F.ρ = B.p from add_sub_cancel_right _ _]
    exact B.end_at

theorem cap (h : B.L.p ≤ B.y ^ 2) : F.L.p ≤ F.A.y ^ 2 := by
  have hm : B.L.m ≤ B.y := by
    by_contra! hg
    exact (not_lt_of_ge ((B.L.bound (B.ypos.trans hg).le).trans h))
      (pow_lt_pow_left₀ hg B.ypos.le (by decide))
  change B.L.val (-F.ρ) ≤ (B.y + F.ρ) ^ 2
  unfold Pair.val quad
  linarith only [h,mul_le_mul_of_nonneg_left hm F.rp.le]

end Axis

end
end SPR.N9.Spaced

