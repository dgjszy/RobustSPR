import SPR.N9.Fold.Denominator
import SPR.N9.Fold.Domain

/-!
# Exact multipliers for the two strict inequalities on the physical chart
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

def foldFee (r : ℝ) :=
  fee P.G P.Y P.fa P.fy P.fd P.fD P.fF P.fC P.fZ r P.fW P.fN

def foldAngle (x l : ℝ) :=
  Fold.angle P.Y P.foldRoot P.b P.fd P.fD P.fF P.fC P.fZ x l

theorem upper_eq : P.fa + P.b * P.Y = P.fd * P.upperH := by
  rw [upperH,← P.fd_eq,mul_comm P.widthQ,mul_assoc,mul_div_cancel₀ _ P.widp.ne']
  linear_combination -P.fa_eq - P.b * P.Y * P.fD_eq

namespace Up
variable {P} (u : P.Up)
include u

theorem fee_neg {r : ℝ} (h : P.cheap P.foldRate r P.rZ P.rC) : P.foldFee r < 0 := by
  have he := mul_pos (mul_pos (mul_pos P.fdp (pow_pos P.fDp 2)) u.fFp) u.fWp
  unfold cheap at h
  rw [foldFee,fee,u.reach_back r,u.fZ_eq,u.fC_eq,← P.fy_eq]
  linarith only [mul_lt_mul_of_pos_right h he]

theorem bad_angle {H x l : ℝ} (he : x = l * H) (hl : 0 < l)
    (h : P.anglePolynomial P.foldRoot H < 0) : P.foldAngle x l < 0 := by
  have hp := mul_pos (mul_pos (pow_pos hl 2) P.fdp) (pow_pos (mul_pos P.fDp u.fFp) 2)
  norm_num only [foldAngle,Fold.angle,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,
    u.fZ_eq,u.fC_eq,he]
  unfold anglePolynomial at h
  linarith only [mul_neg_of_neg_of_pos h hp]

theorem angles : P.foldAngle P.boundH 1 < 0 ∨ P.foldAngle (P.fa + P.b * P.Y) P.fd < 0 := by
  rcases u.angle_ends with h|h
  · exact .inl (u.bad_angle (one_mul _).symm one_pos (u.lower_angle P.hbase h))
  exact .inr (u.bad_angle P.upper_eq P.fdp (u.lower_angle (P.hp.trans u.upperH_gt) h))
end Up
end
end SPR.N9.Plane.Data
