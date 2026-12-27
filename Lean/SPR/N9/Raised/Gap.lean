import SPR.N9.Raised.Upper

/-!
# Substitute the intercept at the raised toll
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Raised
variable (P : Data)

def rT := P.G * (P.p + P.b) * (P.q + P.Lr) / (P.p + P.Lr)
def rZ := P.p * (P.rT - P.Lr) / (P.p + P.rT)
def rC := P.lineC P.Lr P.rZ

namespace Up
variable {P} (u : P.Up)
include u

theorem tr : 0 < P.rT := div_pos
  (mul_pos (mul_pos P.Gp (add_pos P.pp P.bp)) (add_pos P.qp u.Lrp))
  (add_pos P.pp u.Lrp)

theorem at_rate {y : ℝ} (hy : 0 < y) (hh : y < P.q) :
    (y + P.b) * P.M y < y + P.Lr := by
  have he := P.allowance_lt hy hh
  rw [← P.excess_eq] at he
  have h₁ := he.trans u.bound
  rw [allowance] at h₁
  rw [Lr]
  apply lt_of_mul_lt_mul_left _ (add_pos hy P.hp).le
  linarith only [mul_lt_mul_of_pos_left h₁ (add_pos hy P.bp),
    mul_pos (sub_pos.mpr P.bh) u.bonus_pos]

theorem low : P.G * (P.q - P.p) * (1 - P.z / P.p) * (P.p + P.b) <
    (P.c - P.p) * (P.p + P.Lr) := by
  have he := u.at_rate P.up P.uq
  have hu : (P.p + P.b) * P.M P.u < P.p + P.Lr := by
    apply lt_of_mul_lt_mul_right _ (add_pos P.up P.bp).le
    have ht := mul_lt_mul_of_pos_left he (add_pos P.pp P.bp)
    unfold Lr at *
    linarith only [ht,mul_pos u.bonus_pos (sub_pos.mpr P.pu)]
  exact (mul_lt_mul_of_pos_right u.g.near (add_pos P.pp P.bp)).trans
    (by rw [mul_assoc,mul_comm (P.M P.u)]; exact mul_lt_mul_of_pos_left hu (sub_pos.mpr P.pc))

theorem line : P.c < P.lineC P.Lr P.z :=
  u.g.late_line u.Lrp (u.at_rate P.vp P.vq).le

theorem bound_z : P.rZ < P.z := by
  have he := u.line
  rw [lineC,← sub_lt_iff_lt_add',lineRate,div_mul_eq_mul_div,
    lt_div_iff₀ (add_pos P.qp u.Lrp)] at he
  have hh := mul_lt_mul_of_pos_right he (add_pos P.pp u.Lrp)
  have hg := mul_lt_mul_of_pos_right u.low (add_pos P.qp u.Lrp)
  have ht : P.rT * (P.p - P.z) < (P.z + P.Lr) * P.p := by
    rw [rT,div_mul_eq_mul_div,div_lt_iff₀ (add_pos P.pp u.Lrp)]
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr P.pq).le
    rw [one_sub_div P.pp.ne',← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_lt_iff₀ P.pp] at hg
    linarith only [hg,mul_lt_mul_of_pos_right hh P.pp]
  rw [rZ,div_lt_iff₀ (add_pos P.pp u.tr)]
  linarith only [ht]

theorem gap : P.Gap P.rZ P.rC := P.affine_gap u.Lrp u.bound_z.le u.line.le
end Up
end
end SPR.N9.Plane.Data
