import SPR.N9.Residues.Factors

/-!
# Read the three coefficients of the two tests before pairing their roots
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def feeJoint (t : ℝ) := 1 / t - (L.feeX t + L.feeF t + L.feeH t)
def feeSquare (t : ℝ) := 1 / t - (L.feeX t + 2 * L.feeF t)
def feeOdd (t : ℝ) := 1 / t - (L.feeC t + L.feeF t + L.feeH t)

theorem joint_cost {t : ℝ} (h : t ∈ Set.Icc L.a L.b) : Cost L.jointPart t (L.feeJoint t) := by
  have hh := (((L.costX h).mul (L.costF h.2)).mul (L.costH h.2)).mul
    (L.width false (L.ap.trans_le h.1))
  apply hh.weaken
  unfold feeJoint
  linarith

theorem square_cost {t : ℝ} (h : t ∈ Set.Icc L.a L.b) :
    Cost L.squarePart t (L.feeSquare t) := by
  have hh := (((L.costX h).mul (L.costF h.2)).mul (L.costF h.2)).mul
    (L.width true (L.ap.trans_le h.1))
  apply hh.weaken
  unfold feeSquare
  linarith

theorem odd_cost : Cost L.oddPart L.a (L.feeOdd L.a) := by
  have h := L.ab.le
  have hh := ((((Cost.time L.ap).mul (L.costC h)).mul (L.costF h)).mul
    (L.costH h)).mul (L.width true L.ap)
  apply hh.weaken
  unfold feeOdd
  linarith

theorem Pa : L.P.eval L.a = 0 := L.a₀.zero true false (by decide) (by decide)
theorem Pb : L.P.eval L.b = 0 := L.b₀.zero true false (by decide) (by decide)

end Row
end
end SPR.N9.Residues
