import SPR.N9.Quiet.Cover
import SPR.N9.Projection.Quiet

/-!
# Read the endpoints of the conservative affine line
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Quiet
variable (P : Data)

def qi := 1 + P.q
def qj := 1 + 2 * P.q + P.p * P.q
def qu := P.q + P.b
def qa := P.p * P.qi ^ 2 + P.qj * P.qu
def qd := (P.q + P.h) ^ 2
def qf := P.qu * P.qa * P.qd
def qz := P.p * (P.qa * P.qd - P.qi ^ 3 * (P.p + P.b) * P.q)
def qv := P.p * P.qi ^ 3 * (P.p + P.b) * P.b * P.h
def qc := P.p * P.qf + (P.q - P.p) * (P.qz + P.b * P.qa * P.qd)
def qV := (P.q - P.p) * P.qv

theorem qip : 0 < P.qi := add_pos one_pos P.qp
theorem qup : 0 < P.qu := add_pos P.qp P.bp
theorem qdp : 0 < P.qd := pow_pos (add_pos P.qp P.hp) 2

theorem qj_eq : P.qj = P.G * P.qi ^ 2 := by
  have he := add_pos one_pos P.qp
  rw [qj,G,qi,sq,← mul_assoc,div_mul_cancel₀ _ he.ne']
  linarith only [P.lam_eq]
theorem qa_eq : P.qa = P.denomQ * P.qi ^ 2 := by
  rw [qa,P.qj_eq,denomQ,qu]
  ring
theorem qap : 0 < P.qa := P.qa_eq.symm ▸ mul_pos P.denomQp (pow_pos P.qip 2)
theorem qfp : 0 < P.qf := mul_pos (mul_pos P.qup P.qap) P.qdp

theorem qz_eq (y : ℝ) : P.qz - P.qv * y = P.quietZ y * P.qa * P.qd := by
  have h := P.denomQp
  have ht := P.qdp
  rw [qz,qv,quietZ,P.qa_eq,sub_mul,sub_mul,div_mul_eq_mul_div,
    div_mul_eq_mul_div]
  have he : P.toll y * P.qd = P.qi * (P.q + P.b * P.h * y) := div_mul_cancel₀ _ ht.ne'
  field_simp
  linear_combination P.p * (P.p + P.b) * P.qi ^ 2 * he

theorem qz_zero : P.qz = P.quietZ 0 * P.qa * P.qd := by simpa using P.qz_eq 0

theorem quietZ_scale (y : ℝ) : P.quietZ y * P.qf = P.qu * P.qz - P.qu * P.qv * y := by
  rw [qf]
  linear_combination - P.qu * P.qz_eq y

theorem quietC_scale (y : ℝ) : P.quietC y * P.qf = P.qc - P.qV * y := by
  have hu := P.qup
  rw [quietC,lineC,lineRate,qc,qV]
  change (P.p + (P.q - P.p) / P.qu * (P.quietZ y + P.b)) * _ = _
  rw [qf,add_mul,mul_assoc _ (_ + _)]
  field_simp
  linear_combination -(P.q - P.p) * P.qz_eq y
end
end SPR.N9.Plane.Data
