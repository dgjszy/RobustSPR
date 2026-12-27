import SPR.N9.PeakPlace.Mass

/-!
# The same variable change at both left probes
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

def left (z : ℝ) := P.t*q z 1
theorem line {a z : ℝ} (hz : 0 < z) (ha : a < P.t) :
    P.left z-a = (P.t-a)*q z (P.u a) := by
  have h := sub_pos.mpr ha
  unfold left u q
  field_simp
  ring

theorem line_l {z : ℝ} (hz : 0 < z) :
    P.l-P.left z = (P.l-P.t)*q z (-P.v P.l) := by
  have h := sub_pos.mpr P.tl
  unfold left q v
  field_simp
  ring

theorem left_bounds {z : ℝ} (hz : P.model.p < z) :
    P.h < P.left z ∧ P.left z < P.t := by
  have hp := zero_lt_one.trans (P.model.p1.trans hz)
  have hw := qp hp hz
  rw [P.p_eq] at hw
  constructor
  · apply sub_pos.mp
    rw [P.line hp P.ht]
    exact mul_pos (sub_pos.mpr P.ht) hw
  · exact mul_lt_of_lt_one_right P.tp ((div_lt_one hp).mpr (by linarith))

theorem X_left {z : ℝ} (hz : P.model.p < z) :
    P.X (P.left z) = P.X P.t * P.model.sheets z := by
  have hp := zero_lt_one.trans (P.model.p1.trans hz)
  rw [Box.X,P.line hp P.rt,P.line hp P.st,P.line hp P.ht,P.line_l hp,Box.X,
    Model.sheets,P.p_eq]
  change _ = _ * (q z (P.u P.r)*q z (P.u P.s)*q z (P.u P.h)*q z (-P.v P.l))
  ring

theorem j_eq : P.left P.model.G = P.j := by
  have hp := P.tp
  have hv := sub_pos.mpr P.jt
  change P.t*q (P.u P.j) 1 = P.j
  unfold q u
  field_simp
  ring

end Place
end
end SPR.N9.PeakPlace
