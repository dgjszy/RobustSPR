import SPR.N9.Initial.Scan

/-!
# The quadratic and all pole factors restored at the same displacement
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Scan

open Slant (Axis)

variable {B : Data} (F : Axis B)


open Slant.Axis (diff V T₀ R₀)

def g := 1 - F.s * F.h + F.r * F.h ^ 2

theorem units : T F * F.h * F.t = 1 := by
  rw [mul_assoc,T,div_mul_cancel₀ _ (mul_pos F.hp F.tp).ne']

theorem gBound : (T F - 1) * (T F + 1 - s F) ≤ (T F) ^ 2 * g F := by
  have hh : 0 ≤ F.r + F.t ^ 2 - F.s * F.t := by
    have := F.pos
    have := F.lp
    have := B.vpos
    unfold Slant.Axis.r Slant.Axis.s Slant.Axis.t
    field_simp
    unfold Pair.val quad
    linarith only [mul_pos (sq_pos_of_pos F.pos) B.L.pp,B.L.pp]
  have ht : T F * F.h = 1 / F.t := (eq_div_iff F.tp.ne').mpr (units F)
  have hp : (T F) ^ 2 * g F = (T F) ^ 2 - T F * s F + F.r / F.t ^ 2 := by
    unfold g s
    rw [show (T F) ^ 2 * (1 - F.s * F.h + F.r * F.h ^ 2) =
      (T F) ^ 2 - T F * F.s * (T F * F.h) + F.r * (T F * F.h) ^ 2 by ring,ht]
    ring
  rw [hp]
  have he : s F - 1 ≤ F.r / F.t ^ 2 := by
    have := F.tp
    unfold s
    field_simp
    linarith only [hh]
  linarith only [he]

theorem minus (a : ℝ) : 1 + a * (-F.h) = (T F - a / F.t) / T F := by
  rw [eq_div_iff (tp F).ne']
  have := F.tp
  field_simp
  linarith only [congrArg (fun u => a * u) (units F)]

theorem plus (a : ℝ) : 1 - a * (-F.h) = (T F + a / F.t) / T F := by
  simpa [neg_div,sub_eq_add_neg] using minus F (-a)

end Scan

end
end SPR.N9.Initial

