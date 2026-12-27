import SPR.N8.Projection566.Pay

/-!
# Radical and rational forms of the first chord inequality
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def arc := P.σ * P.ε
def edgeRoot := √P.g * √P.q

theorem arc_pos : 0 < P.arc := mul_pos P.σp P.εp

theorem root_sq : P.edgeRoot ^ 2 = P.g * P.q := by
  rw [edgeRoot, mul_pow, Real.sq_sqrt P.gp.le, Real.sq_sqrt P.qp.le]

theorem gqb : P.g * P.q < P.b := by
  have h := (mul_pos (mul_pos P.arc_pos (sub_pos.mpr P.q1)) P.bp).trans P.chord
  exact sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr (P.bc.trans P.c1).le))

theorem root_lt : P.edgeRoot < 1 := by
  have h := P.gqb.trans (P.bc.trans P.c1)
  nlinarith only [P.root_sq, h]

theorem arc_bound : P.arc * (1 - P.q) < (1 - P.edgeRoot)^2 := by
  apply lt_of_mul_lt_mul_right _ P.bp.le
  apply P.chord.trans_le
  linarith only [sq_nonneg (P.b - P.edgeRoot), P.root_sq,
    congrArg (fun t => P.b * t) P.root_sq]

theorem arc_gap : P.arc < 1 - P.edgeRoot := by
  have hh := lt_mul_of_one_lt_left P.qp P.g1
  have hz : P.q < P.edgeRoot := by
    have he : 0 ≤ P.edgeRoot := by unfold edgeRoot; positivity
    nlinarith only [P.root_sq, hh, he, P.root_lt]
  have hu := P.arc_bound
  rw [sq] at hu
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left
    (sub_lt_sub_left hz 1) P.arc_pos).trans hu) (sub_nonneg.mpr P.root_lt.le)

theorem arc_one : P.arc < 1 :=
  P.arc_gap.trans_le (sub_le_self _ (by unfold edgeRoot; positivity))

/-- Rationalizing the smaller root removes subtraction between square
roots, which is useful at the edges of the closed cells. -/
theorem arc_cap :
    P.q < ((1 - P.arc) / (√P.g + √(P.arc * (P.o + P.arc))))^2 := by
  have h := P.arc_pos
  have hu := P.op
  have hr := P.gp
  have hh := P.qp
  have he : (√(P.arc * (P.o + P.arc)) * √P.q)^2 < (1 - P.edgeRoot - P.arc)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le, o]
    have hd := mul_lt_mul_of_pos_left P.arc_bound (sub_pos.mpr P.arc_one)
    linear_combination hd + -P.arc * P.root_sq
  have hc := sub_pos.mpr P.arc_gap
  have ht : √(P.arc * (P.o + P.arc)) * √P.q < 1 - P.edgeRoot - P.arc := by
    nlinarith only [he, hc]
  have hc' : √P.q < (1 - P.arc) / (√P.g + √(P.arc * (P.o + P.arc))) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold edgeRoot at ht
    linarith only [ht]
  exact (Real.sq_sqrt hh.le).symm.trans_lt
    (pow_lt_pow_left₀ hc' (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0))

end Profile

end
end SPR.N8.Projection566
