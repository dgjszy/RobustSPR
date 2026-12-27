import SPR.N9.Fold.Pair

/-!
# Recover both closed charts of the angle-price comparison
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

def fa := P.q / P.qi
def fD := 1 - P.fa
def fd := 1 + P.fa
def fy := P.x * P.fa
def ft := (1 - P.b) / P.b
def fu := (1 - P.Y) / (P.fa * P.ft ^ 2)
def fl := 1 - P.fD / (2 * P.b * P.Y)

theorem fap : 0 < P.fa := div_pos P.qp P.qip
theorem fa1 : P.fa < 1 := (div_lt_one P.qip).mpr (lt_add_of_pos_left _ one_pos)
theorem fDp : 0 < P.fD := sub_pos.mpr P.fa1
theorem fdp : 0 < P.fd := add_pos one_pos P.fap
theorem fyp : 0 < P.fy := mul_pos P.xp P.fap
theorem ftp : 0 < P.ft := div_pos (sub_pos.mpr P.b1) P.bp
theorem fD_eq : P.qi * P.fD = 1 := by
  rw [fD,fa,mul_sub,mul_one,mul_div_cancel₀ _ P.qip.ne',qi]
  ring
theorem fa_eq : P.q * P.fD = P.fa := by
  have he := P.fD_eq
  unfold qi at he
  linarith only [he,show P.fD = 1 - P.fa from rfl]
theorem fy_eq : P.p * P.fD = P.fy := by
  rw [fy,← P.fa_eq,← mul_assoc,P.xq]
theorem fd_eq : P.widthQ * P.fD = P.fd := by
  rw [widthQ,fd]
  have he := P.fD_eq
  unfold qi at he
  linarith only [P.fa_eq,he]

theorem fG_eq : 1 - (1 - P.x) * P.fa ^ 2 = P.G := by
  have ht : P.qi ^ 2 = P.qj + (1 - P.x) * P.q ^ 2 := by
    rw [qi,qj]
    linear_combination P.q * P.xq
  apply mul_right_cancel₀ (pow_pos P.qip 2).ne'
  rw [sub_mul,one_mul,← P.qj_eq, mul_assoc,← mul_pow,
    show P.fa * P.qi = P.q from div_mul_cancel₀ _ P.qip.ne',ht]
  ring

theorem ft_eq : P.b * (1 + P.ft) = 1 := by
  rw [ft,mul_add,mul_one,mul_div_cancel₀ _ P.bp.ne']
  ring

namespace Up
variable {P} (u : P.Up)
include u

theorem fl_unit : LowJet.Unit P.fl := by
  have ht := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) P.bp) P.Yp
  refine ⟨sub_nonneg.mpr ((div_le_one ht).mpr ?_),sub_le_self _ (div_pos P.fDp ht).le⟩
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ P.qip.le
  linarith only [u.bY,P.fD_eq]

theorem fund : 1 - P.Y < P.fa * P.ft ^ 2 := by
  have hh := u.positive.trans (u.g.excess_lt P.bp P.bh)
  rw [P.excess_diag,sub_pos] at hh
  have ht := P.qup
  unfold qu at ht
  rw [← mul_div_assoc,div_lt_div_iff₀ ht ht] at hh
  have he := lt_of_mul_lt_mul_right hh ht.le
  rw [fa,ft]
  have hb := P.bp
  have hi := P.qip
  field_simp
  linarith only [he]

theorem fu_unit : LowJet.Unit P.fu :=
  ⟨(div_pos (sub_pos.mpr u.g.Y1) (mul_pos P.fap (pow_pos P.ftp 2))).le,
    (div_le_one (mul_pos P.fap (pow_pos P.ftp 2))).mpr u.fund.le⟩
end Up
end
end SPR.N9.Plane.Data
