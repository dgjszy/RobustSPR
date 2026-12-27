import SPR.N9.Raised.Gap

/-!
# Common positive multipliers for both endpoints in the raised chart
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Raised
variable (P : Data)

def rA := 2 * (P.p + P.b) * P.widthQ + (2 * P.smallB) * P.q * P.uR
def rV := 2 * (P.q + P.b) * P.widthQ + (2 * P.smallB) * P.q * P.uR
def rF := P.p * P.qi ^ 2 * P.rA + P.qj * (P.p + P.b) * P.rV
def rNumer := P.p * P.rF + P.qj * (P.q - P.p) * (P.p + P.b) * P.rA
def rFloor := P.p * (2 * P.rF * P.widthQ - P.qi ^ 2 * P.rA ^ 2)

theorem uR_eq : P.q * P.uR = P.qi * P.Y - 1 := mul_div_cancel₀ _ P.qp.ne'
theorem wR_eq : 1 + P.q * P.uR = P.qi * P.Y := by rw [P.uR_eq]; ring
theorem rA_eq : P.rA = 2 * (P.p + P.Lr) * P.widthQ := by
  rw [rA,Lr]
  have he : P.bonus * P.widthQ = P.smallB * (P.qi * P.Y - 1) := div_mul_cancel₀ _ P.widp.ne'
  rw [mul_assoc _ P.q P.uR,P.uR_eq,mul_assoc 2 P.smallB,← he]
  ring
theorem rV_eq : P.rV = 2 * (P.q + P.Lr) * P.widthQ := by
  have he := P.rA_eq
  rw [rA] at he
  rw [rV]
  linarith only [he]

namespace Up
variable {P} (u : P.Up)
include u

theorem rAp : 0 < P.rA := by
  rw [P.rA_eq]
  exact mul_pos (mul_pos (by norm_num) (add_pos P.pp u.Lrp)) P.widp

theorem rT_eq : P.rT * P.rA = P.G * (P.p + P.b) * P.rV := by
  rw [P.rA_eq,P.rV_eq,rT]
  have he := add_pos P.pp u.Lrp
  field_simp

theorem rF_eq : P.rF = (P.p + P.rT) * P.rA * P.qi ^ 2 := by
  rw [rF,P.qj_eq,add_mul P.p P.rT,u.rT_eq]
  ring

theorem rFp : 0 < P.rF := by
  rw [u.rF_eq]
  exact mul_pos (mul_pos (add_pos P.pp u.tr) u.rAp) (pow_pos P.qip 2)

theorem rZ_eq : P.rFloor = P.rZ * (2 * P.rF * P.widthQ) := by
  rw [rFloor,u.rF_eq,rZ]
  have he := add_pos P.pp u.tr
  rw [P.rA_eq]
  field_simp
  ring

theorem rC_eq : P.rNumer = P.rC * P.rF := by
  have hz : P.rZ + P.Lr = P.rT * (P.p + P.Lr) / (P.p + P.rT) := by
    rw [rZ,div_add' _ _ _ (add_pos P.pp u.tr).ne']
    ring
  rw [rNumer,rC,lineC,lineRate,hz,add_mul P.p (_ * _),P.qj_eq]
  congr 1
  have he := add_pos P.pp u.Lrp
  rw [u.rF_eq,show P.rT * (P.p + P.Lr) = P.G * (P.p + P.b) * (P.q + P.Lr) from
    div_mul_cancel₀ _ he.ne']
  have ht := add_pos P.qp u.Lrp
  have hi := add_pos P.pp u.tr
  field_simp
end Up
end
end SPR.N9.Plane.Data
