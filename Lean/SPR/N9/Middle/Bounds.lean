import SPR.N9.Middle.Region
import SPR.N9.Fold.Close

/-!
# The admissible strip from the actual odd contact comparison
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

def mB := P.b / P.h
def mU := P.b / P.q
def mM := P.h * P.μ
def mR := P.s / Real.sqrt P.μ

theorem mBp : 0 < P.mB := div_pos P.bp P.hp
theorem mB1 : P.mB < 1 := (div_lt_one P.hp).mpr P.bh
theorem mUp : 0 < P.mU := div_pos P.bp P.qp
theorem mMp : 0 < P.mM := mul_pos P.hp P.mp
theorem mM1 : P.mM < 1 := (mul_lt_of_lt_one_right P.hp P.m1).trans P.h1
theorem mRp : 0 < P.mR := div_pos P.sp (Real.sqrt_pos.mpr P.mp)
theorem mRq : P.mR * Real.sqrt P.μ = P.s := div_mul_cancel₀ _ (Real.sqrt_pos.mpr P.mp).ne'
theorem mUq : P.mU * P.q = P.b := div_mul_cancel₀ _ P.qp.ne'
theorem mBh : P.mB * P.h = P.b := div_mul_cancel₀ _ P.hp.ne'
theorem mBM : P.mB * P.mM = P.μ * P.b := by
  rw [mM,← mul_assoc,P.mBh,mul_comm]

theorem mY : P.mM * P.mR ^ 2 = P.h * P.Y := by
  rw [mM,mR,div_pow,Real.sq_sqrt P.mp.le,P.ss,mul_assoc,mul_div_cancel₀ _ P.mp.ne']

private theorem mean {a x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : a ^ 4 < x * y * z ^ 2) : 4 * a < x + y + 2 * z := by
  have h₁ : x * y ≤ ((x + y) / 2) ^ 2 := by linarith only [sq_nonneg (x - y)]
  have h₂ : (x + y) / 2 * z ≤ ((x + y + 2 * z) / 4) ^ 2 := by
    linarith only [sq_nonneg (x + y - 2 * z)]
  have h₃ : a ^ 4 < ((x + y + 2 * z) / 4) ^ 4 := by
    apply lt_of_lt_of_le (h.trans_le (mul_le_mul_of_nonneg_right h₁ (sq_nonneg z)))
    rw [← mul_pow,show 4 = 2 * (2:ℕ) by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₂ _
  by_contra! hn
  exact h₃.not_ge (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _)

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem mR1 : P.mR < 1 :=
  (div_lt_one (Real.sqrt_pos.mpr P.mp)).mpr (Real.sqrt_lt_sqrt P.Yp.le g.gain_lt)

theorem strip : P.mU < 1 + (2 - 4 * P.mM) * P.mB := by
  have hq := P.qp
  have hb := P.bp
  have hh := P.hp
  have hp := P.pp
  have ho := mean (a := 1 + P.μ * P.p)
    (div_pos (sub_pos.mpr P.pq) hq) (div_pos (add_pos hp hb) hb)
    (div_pos (add_pos hp hh) hh) (by field_simp; linarith only [g.odd])
  rw [mU,mM,mB]
  field_simp at ho ⊢
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [ho]

theorem region : Region P.x P.mB P.mU P.mM P.mR :=
  ⟨⟨P.xp.le,P.x1.le⟩,⟨P.mBp.le,P.mB1.le⟩,P.mUp,P.mMp,P.mM1,⟨P.mRp.le,g.mR1.le⟩,g.strip⟩
end Ridge

end
end SPR.N9.Plane.Data
