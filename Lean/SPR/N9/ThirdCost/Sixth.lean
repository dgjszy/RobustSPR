import SPR.N9.ThirdCost.Log

/-!
# Eliminating the amplitude at the sixth contact
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def mid := Real.log M.κ - Real.log M.σ + gap M.r M.g + gap M.s M.g -
    gap M.c M.g - gap M.η M.g

theorem sixth :
    M.credit = M.mid + gap M.g M.h + gap M.g M.l - gap M.g M.L - gap M.g M.j +
      gap M.a M.i + gap M.a M.k + gap M.a M.n -
      gap M.a M.d - gap M.a M.B - gap M.a M.z - gap M.a M.o := by
  have hz := M.at_g
  rw [M.lowerEval,M.weakC,M.H_low] at hz
  have h₁ := ((Tag.same M.kp).mul
    ((((Tag.up (M.rb.trans M.bg)).mul (Tag.up M.sg)).mul (Tag.down M.gh)).mul (Tag.down M.gl))).mul
    (((Tag.up M.ig).mul (Tag.down M.gk)).mul (Tag.down M.gn))
  have h₂ := ((Tag.same M.sp).mul
    ((((Tag.up (M.cs.trans M.sg)).mul (Tag.up M.dg)).mul (Tag.down M.gj)).mul (Tag.down M.gz))).mul
    ((((Tag.up (M.ηu.trans M.ug)).mul (Tag.down M.gB)).mul (Tag.down M.gL)).mul (Tag.down M.go'))
  have he := h₁.read h₂.neg (eq_neg_of_add_eq_zero_left hz)
  simp only [credit,M.charge,mid,gap_symm M.g M.i,gap_symm M.g M.d]
  linarith only [he]

end
end SPR.N9.LastSeven.Face
