import SPR.N9.Fold.Chart

/-!
# Recover the two lower distances in the bounded chart
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

def fP := P.fy + P.b * P.fD
def fU := P.fa + P.b * P.fD
def fV := P.fa + P.boundH * P.fD
def fJ := P.fy + P.boundH * P.fD
def fA := P.fd * P.fP + P.smallB * P.fD * (P.Y - P.fD)
def fB := P.fd * P.fU + P.smallB * P.fD * (P.Y - P.fD)
def fF := P.fy * P.fA + P.G * P.fP * P.fB
def fC := P.fy * P.fF + P.G * (P.fa - P.fy) * P.fP * P.fA
def fZ := P.fy * (P.fd * P.fF - P.fA ^ 2)

theorem fP_eq : P.fP = (P.p + P.b) * P.fD := by rw [fP,add_mul,P.fy_eq]
theorem fU_eq : P.fU = (P.q + P.b) * P.fD := by rw [fU,add_mul,P.fa_eq]
theorem fV_eq : P.fV = (P.q + P.boundH) * P.fD := by rw [fV,add_mul,P.fa_eq]
theorem fJ_eq : P.fJ = (P.p + P.boundH) * P.fD := by rw [fJ,add_mul,P.fy_eq]

theorem small_eq : P.smallB * (P.Y - P.fD) = P.fd * P.bonus := by
  rw [← P.fd_eq, mul_comm P.widthQ,mul_assoc,
    show P.widthQ * P.bonus = P.smallB * (P.qi * P.Y - 1) from
      mul_div_cancel₀ _ P.widp.ne']
  linear_combination -P.smallB * P.Y * P.fD_eq

theorem fA_eq : P.fA = (P.p + P.Lr) * P.fD * P.fd := by
  rw [fA,P.fP_eq,mul_right_comm P.smallB,P.small_eq,Lr]
  ring
theorem fB_eq : P.fB = (P.q + P.Lr) * P.fD * P.fd := by
  rw [fB,P.fU_eq,mul_right_comm P.smallB,P.small_eq,Lr]
  ring

namespace Up
variable {P} (u : P.Up)
include u

theorem fAp : 0 < P.fA := by
  rw [P.fA_eq]
  exact mul_pos (mul_pos (add_pos P.pp u.Lrp) P.fDp) P.fdp

theorem fF_eq : P.fF = (P.p + P.rT) * P.fD * P.fA := by
  rw [fF,← P.fy_eq,P.fP_eq,P.fB_eq,P.fA_eq,rT]
  have he := add_pos P.pp u.Lrp
  field_simp

theorem fFp : 0 < P.fF := by
  rw [u.fF_eq]
  exact mul_pos (mul_pos (add_pos P.pp u.tr) P.fDp) u.fAp

theorem fZ_eq : P.fZ = P.rZ * (P.fd * P.fD * P.fF) := by
  rw [fZ,← P.fy_eq,u.fF_eq,rZ,P.fA_eq]
  have ht := add_pos P.pp u.tr
  field_simp
  ring

theorem fC_eq : P.fC = P.rC * (P.fD * P.fF) := by
  have ht : P.rC = P.p + P.G * (P.q - P.p) * (P.p + P.b) / (P.p + P.rT) := by
    apply mul_right_cancel₀ u.rFp.ne'
    rw [← u.rC_eq,rNumer,P.qj_eq,add_mul P.p _ P.rF]
    congr 1
    rw [u.rF_eq]
    have he := add_pos P.pp u.tr
    field_simp
  rw [fC,ht,← P.fy_eq,← P.fa_eq,P.fP_eq,u.fF_eq]
  have he := add_pos P.pp u.tr
  field_simp
end Up
end
end SPR.N9.Plane.Data
