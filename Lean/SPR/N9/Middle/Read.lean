import SPR.N9.Middle.Dial

/-!
# Common positive clearing factor for Z and C
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

def mK (i j : ℝ) := g₁ P.mB P.mU i j * (j * (P.mB + P.mU) ^ 2)
def mF₀ (i j : ℝ) := Middle.base P.x P.mB P.mU i j
def mF (i j : ℝ) := (1 + P.mU) * P.mF₀ i j
def mSub (i j : ℝ) := Middle.subtract P.mB P.mU P.my i j
def mZ₀ (i j : ℝ) := P.x * (P.mF₀ i j - (P.x + P.mU) * P.mSub i j)
def mZn (i j : ℝ) := (1 + P.mU) * P.mZ₀ i j
def mCn (i j : ℝ) := P.x * P.mF i j + (1 - P.x) * (P.mZ₀ i j + P.mU * P.mF₀ i j)

namespace Dial
variable {P : Data} {i j R : ℝ} (h : P.Dial i j R)
include h

theorem sub_eq : P.mSub i j = P.mT R * P.mK i j := by
  norm_num only [mSub,Middle.subtract,Cross.Cone.N,Nat.cast_one,h.toll,mK]
  ring

theorem F₀ : P.mF₀ i j = P.mD R / P.q * P.mK i j := by
  norm_num only [mF₀,Middle.base,Cross.Cone.N,Nat.cast_one]
  rw [h.geo,mK,mD,x,mU]
  have hq := P.qp
  field_simp

theorem Fp : 0 < P.mF i j := by
  rw [mF,h.F₀]
  exact mul_pos (add_pos one_pos P.mUp) (mul_pos (div_pos (P.mDp h.rp) P.qp)
    (mul_pos h.gp (mul_pos h.jp (pow_pos (add_pos P.mBp P.mUp) 2))))

theorem Z₀ : P.mZ₀ i j = P.mz R * P.mF₀ i j := by
  have hq := P.qp
  have hd := P.mDp h.rp
  rw [mZ₀,h.F₀,h.sub_eq,mz,mZ,x,mU]
  field_simp

theorem Zn : P.mZn i j = P.mz R * P.mF i j := by
  rw [mZn,h.Z₀,mF,mul_left_comm]

theorem Cn : P.mCn i j = P.mc R * P.mF i j := by
  have hu := P.mUp
  rw [mCn,h.Z₀,P.mc_eq,mF]
  field_simp
end Dial

end
end SPR.N9.Plane.Data
