import SPR.N9.Jump.Substitute
import SPR.N9.LowJet.Scale

/-!
# Use the same physical limit in both polynomial prices
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def jI := P.p + 1
def jH := (P.p + P.L) * P.jI
def jT := (P.jI + P.lam) * (P.p + P.b) * P.T₁
def jF := P.p * P.jH + P.jT
def jZ := P.p * (P.jT - P.L * P.jH)
def jC := P.p * P.jF + P.lam * (P.jI + P.lam) * (P.p + P.b) * P.jH
def jX := P.p * (1 - P.lam)
def jY := P.p + P.lam
def jD := P.jX ^ 2 + P.jX * P.jY + P.jY ^ 2
def jG := (P.jI + P.lam) * (1 - P.lam)
def jN := P.p * P.jG * P.jD + (P.jI + P.lam) * P.jY ^ 3

theorem jIp : 0 < P.jI := add_pos P.pp one_pos
theorem jHp : 0 < P.jH := mul_pos (add_pos P.pp P.Lp) P.jIp
theorem jFp : 0 < P.jF := add_pos (mul_pos P.pp P.jHp)
  (mul_pos (mul_pos (add_pos P.jIp P.lp) (add_pos P.pp P.bp)) P.T₁p)
theorem jXp : 0 < P.jX := mul_pos P.pp (sub_pos.mpr P.lam_one)
theorem jYp : 0 < P.jY := add_pos P.pp P.lp
theorem jDp : 0 < P.jD := add_pos (add_pos (pow_pos P.jXp 2)
  (mul_pos P.jXp P.jYp)) (pow_pos P.jYp 2)

theorem tau_scaled : P.τ * P.jH = P.jT := by
  have hh := add_pos P.pp P.Lp
  have hi := add_pos one_pos P.pp
  rw [τ,η,jH,jT,jI,add_comm P.p 1]
  field_simp

theorem jF_eq : P.jF = (P.p + P.τ) * P.jH := by rw [add_mul,P.tau_scaled,jF]

theorem jZ_eq : P.jZ = P.Z₁ * P.jF := by
  rw [P.jF_eq,Z₁,← mul_assoc,div_mul_cancel₀ _ (add_pos P.pp P.tau_pos).ne',
    jZ,← P.tau_scaled]
  ring

theorem jC_eq : P.jC = P.C₁ * P.jF := by
  have he : (P.Z₁ + P.L) * P.jF = P.jT * (P.p + P.L) := by
    rw [add_mul,← P.jZ_eq,jZ,jF]
    ring
  rw [C₁,add_mul,mul_assoc P.ν,he,jC]
  congr 1
  rw [jT,ν,jH,jI,add_comm P.p 1]
  have h := P.T₁p
  field_simp

theorem jG_eq : P.jG = P.G * P.jI := by
  rw [G,jG,jI,add_comm P.p 1,div_mul_eq_mul_div,eq_div_iff (add_pos one_pos P.qp).ne']
  linear_combination -(1 + P.p + P.lam) * P.lam_eq

theorem jY_eq : P.jY = P.q * (1 - P.lam) := by
  rw [jY]
  linarith only [P.lam_eq]

theorem j_limit : (P.limit (P.x ^ 3) - P.p) * P.jD * (1 - P.lam) = P.jY ^ 3 := by
  have he : P.x * P.jY = P.jX := by rw [P.jY_eq,← mul_assoc,P.xq,jX]
  have ht : (P.q - P.p) * (1 - P.lam) = P.jY * (1 - P.x) := by
    rw [mul_sub P.jY _,mul_one,mul_comm P.jY P.x,he,P.jY_eq,jX]; ring
  rw [limit,add_sub_cancel_left,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_iff P.reach_x.ne',mul_right_comm,ht,jD,← he]
  ring

theorem jN_eq : P.jN = P.G * P.limit (P.x ^ 3) * P.jI * P.jD := by
  have he : P.jN = P.jG * P.limit (P.x ^ 3) * P.jD := by
    rw [jN,jG,← P.j_limit]
    ring
  rw [he,P.jG_eq,mul_right_comm P.G]
end
end SPR.N9.Plane.Data
