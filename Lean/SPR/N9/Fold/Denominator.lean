import SPR.N9.Fold.Reach
import SPR.N9.Fold.Frame

/-!
# Restore the actual fourth limit with no division at a cube face
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

def fL := P.fD + P.fy * P.Y
def fM := P.fD + P.fa * P.Y
def fN := P.fU * P.fV * P.fL ^ 3
def fW := reach P.x P.fa P.fU P.fV P.fP P.fJ P.fL P.fM P.Y

theorem fL_eq : P.fL = (1 + P.Y * P.p) * P.fD := by rw [fL,← P.fy_eq]; ring
theorem fM_eq : P.fM = (1 + P.Y * P.q) * P.fD := by rw [fM,← P.fa_eq]; ring
theorem fNp : 0 < P.fN := by
  rw [fN,P.fU_eq,P.fV_eq,P.fL_eq]
  exact mul_pos (mul_pos (mul_pos P.qup P.fDp) (mul_pos (add_pos P.qp P.hbase) P.fDp))
    (pow_pos (mul_pos (P.yscale P.pp) P.fDp) 3)

theorem fN_eq : P.fN * P.foldRate = P.x * P.fP * P.fJ * P.fM ^ 3 := by
  rw [fN,foldRate,P.fU_eq,P.fV_eq,P.fL_eq,P.fM_eq,P.fP_eq,P.fJ_eq,x]
  have h₁ := add_pos P.qp P.bp
  have h₂ := add_pos P.qp P.hbase
  have h₃ := P.yscale P.pp
  have h₄ := P.qp
  field_simp

theorem fW_eq : (1 - P.x) * P.fW = P.fN * (1 - P.foldRate) := by
  rw [mul_sub P.fN,mul_one,P.fN_eq]
  exact reach_id P.x P.fa P.b P.boundH P.Y P.fD

namespace Up
variable {P} (u : P.Up)
include u

theorem foldRate_lt : P.foldRate < 1 := u.foldRate_le.trans_lt P.w1
theorem fWp : 0 < P.fW := pos_of_mul_pos_right
  (P.fW_eq.trans_gt (mul_pos P.fNp (sub_pos.mpr u.foldRate_lt))) (sub_pos.mpr P.x1).le

theorem reach_back (r : ℝ) :
    (P.fy + r * P.fD) * P.fW + P.fa * P.fN =
    (P.limit P.foldRate + r) * P.fD * P.fW := by
  have he : (P.q - P.p) * P.fD * P.fW = P.fa * P.fN * (1 - P.foldRate) := by
    rw [sub_mul,P.fa_eq,P.fy_eq,fy]
    linear_combination P.fa * P.fW_eq
  rw [← P.fy_eq,limit,add_right_comm P.p,add_mul (P.p + r),add_mul ((P.p + r) * P.fD),
    add_mul P.p r,div_mul_eq_mul_div,div_mul_eq_mul_div,he,
    mul_div_cancel_right₀ _ (sub_pos.mpr u.foldRate_lt).ne']
end Up
end
end SPR.N9.Plane.Data
