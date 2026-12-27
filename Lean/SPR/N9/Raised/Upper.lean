import SPR.N9.Raised.Excess
import SPR.N9.Raised.Separation

/-!
# A single excess bound and its exact point of parameterization
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Raised
variable (P : Data)

def uR := (P.qi * P.Y - 1) / P.q
def Lr := P.b + P.bonus
def highB : Bool := decide (1 / 2 ≤ P.b)

/-- Both angle branches use these hypotheses without a condition on μ. -/
structure Up : Prop where
  g : P.Ridge
  hq : 1 < P.M P.q

namespace Up
variable {P} (u : P.Up)
include u

theorem positive : 0 < P.excess P.h := by
  rw [P.excess_eq,allowance]
  exact mul_pos (add_pos P.qp P.hp) (sub_pos.mpr u.hq)

theorem bound : P.excess P.h < P.bonus := by
  have he := u.g.excess_lt P.hbase u.g.base_lt
  rw [boundH] at he
  unfold bonus smallB
  rcases le_total P.b (1/2) with hb|hb
  · rw [max_eq_left hb,P.excess_half] at he
    rw [min_eq_right hb]
    exact he.trans_le (div_le_div_of_nonneg_right (by linarith only [hb]) P.widp.le)
  rw [max_eq_right hb] at he
  rw [min_eq_left hb]
  exact he.trans_le (u.g.diag_bound hb)

theorem bY : 1 / 2 < P.qi * P.b * P.Y := by
  have he := u.positive.trans (u.g.excess_lt (by norm_num) u.g.high)
  rw [P.excess_half] at he
  rw [lt_div_iff₀ P.widp,zero_mul] at he
  exact sub_pos.mp he

theorem bonus_pos : 0 < P.bonus := u.positive.trans u.bound
theorem Lrp : 0 < P.Lr := add_pos P.bp u.bonus_pos

theorem w1 : 1 < P.qi * P.Y := by
  have he := u.bonus_pos
  rw [bonus,lt_div_iff₀ P.widp,zero_mul] at he
  exact sub_pos.mp (pos_of_mul_pos_right he P.smallBp.le)

theorem up : 0 < P.uR := div_pos (sub_pos.mpr u.w1) P.qp
theorem u1 : P.uR < 1 := by
  rw [uR,div_lt_one P.qp]
  have he := mul_lt_of_lt_one_right P.qip u.g.Y1
  unfold qi at *
  linarith only [he]

theorem window : Window P.highB P.p P.q P.b P.uR := by
  refine ⟨P.pp,P.pq,P.bp,P.b1,?_,?_,u.up,u.u1⟩
  · intro hb
    have he := u.bY.trans (mul_lt_of_lt_one_right (mul_pos P.qip P.bp) u.g.Y1)
    unfold qi at he
    simp only [highB,decide_eq_false_iff_not,not_le] at hb
    exact ⟨by linarith only [he],hb.le⟩
  intro hb
  exact of_decide_eq_true hb

theorem upperH_gt : P.h < P.upperH := by
  have he := u.positive
  rw [excess,sub_pos,lt_div_iff₀ (add_pos P.qp P.hp)] at he
  rw [upperH,lt_div_iff₀ P.widp,widthQ]
  have hh := mul_pos (mul_pos P.qp (sub_pos.mpr P.h1)) (sub_pos.mpr u.g.high)
  have hj : P.qi * P.q = P.q + P.q ^ 2 := by unfold qi; ring
  apply lt_of_mul_lt_mul_left _ P.hp.le
  linarith only [he,hh,hj]
end Up
end
end SPR.N9.Plane.Data
