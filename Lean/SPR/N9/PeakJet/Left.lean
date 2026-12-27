import SPR.N9.PeakJet.Model

/-!
# The two evaluations to the left of the peak share one ratio bound
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

/-- Ratio of a linear factor with reciprocal distance y at t(1-1/z). -/
def q (z y : ℝ) := (z-y)/z

theorem qp {z y : ℝ} (hz : 0 < z) (hy : y < z) : 0 < q z y :=
  div_pos (sub_pos.mpr hy) hz

theorem qm {z y t : ℝ} (hz : 0 < z) (hy : y ≤ t) : q z t ≤ q z y :=
  div_le_div_of_nonneg_right (sub_le_sub_left hy _) hz.le

namespace Model
variable (M : Model)

theorem p1 : 1 < M.p := lt_add_of_lt_of_nonneg M.a1 M.ep.le
theorem pA : M.a < M.p := lt_add_of_pos_right _ M.ep

def Z := den M.a M.e/5
theorem pZ : M.p < M.Z := by
  norm_num [Z,p,den,Cross.Cone.N]; linarith [M.ep]
theorem Zp : 0 < M.Z := zero_lt_one.trans (M.p1.trans M.pZ)
theorem Z1 : 0 < q M.Z 1 := qp M.Zp (M.p1.trans M.pZ)

def sheets (z : ℝ) := q z M.R*q z M.H*q z M.p*q z (-M.l)
def cap (z : ℝ) := q z 1^4*q z M.a^2*q z M.B^2

theorem left {z b : ℝ} (hz : M.p < z) (h : b*M.sheets z ≤ M.cap z) :
    b*(q z M.p*q z (-M.l)) ≤ q z 1^4*q z M.a^2 := by
  have hp := zero_lt_one.trans (M.p1.trans hz)
  have ha := M.pA.trans hz
  have hh := M.HI.trans M.IB
  have hr := M.RC.trans M.CH
  have hu := M.BA.trans ha
  have h1 : q z M.B^2 ≤ q z M.R * q z M.H := by
    rw [sq]
    exact mul_le_mul (qm hp (hr.trans hh).le) (qm hp hh.le)
      (qp hp hu).le (qp hp (hr.trans (hh.trans hu))).le
  apply le_of_mul_le_mul_right _ (mul_pos (qp hp (hr.trans (hh.trans hu)))
    (qp hp (hh.trans hu)))
  rw [show b*(q z M.p*q z (-M.l))*(q z M.R*q z M.H) = b*M.sheets z by
    unfold sheets; ring]
  exact h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end Model
end
end SPR.N9.PeakJet
