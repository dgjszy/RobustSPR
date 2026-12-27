import SPR.N8.Stack.Screen

/-!
# Projection of a short terminal gap onto three coordinates
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8.Stack

/-- The reciprocal gap from the third weak root to the larger terminal position. -/
def rate (F : Scale) := F.z / (1 - F.y)

def bound (F : Scale) :=
  F.m + F.R * (1 - (1 - F.s) * (1 - F.m)) / (1 + F.s * F.R * (1 + 13 / 10 / F.a))

def rebate (F : Scale) := max 0 (1 - F.k ^ 2 / (1 - F.k ^ 2) / (1 + F.z))

def allowance (F : Scale) (x : ℝ) :=
  F.V * (1 + F.s / F.m * rebate F) / (1 + x / rate F / (1 + F.z))

/-- The four tests using information that cannot be read from the unshifted cover. -/
structure Trial (F : Scale) : Prop extends Observations F where
  bottom : F.m ≤ rate F
  top : rate F ≤ bound F
  deposit : F.I ≤ 4 * F.s * (F.V / (1 + (1 - F.y) / (1 + F.z))) ^ 2
  payment : ∀ x, 0 ≤ x → x ≤ F.A → F.W ≤ allowance F x
  joint : ∀ a b c s : ℝ, F.a ≤ a → F.a + F.b ≤ a + b → 0 < b →
    F.A ≤ c → 0 < s → s ≤ F.s → tangent a b c s

variable (F : Scale)

theorem positive : 0 < rate F := div_pos F.zp (sub_pos.mpr F.yt)

theorem mpos : 0 < F.m := by
  have hh := sub_pos.mpr F.at'
  have hc := sq_pos_of_pos F.kp
  rw [Scale.m,sub_pos,div_lt_one (add_pos one_pos F.qp)]
  linarith only [F.ap,F.qp,mul_pos hh hc]

theorem mt : F.m < 1 := sub_lt_self _ (div_pos
  (mul_pos (sub_pos.mpr F.at') (sub_pos.mpr (pow_lt_one₀ F.kp.le F.kt (by decide))))
  (add_pos one_pos F.qp))

theorem inverse : 1 / F.z = 1 / rate F + F.h := by
  have hz := F.zp
  have hy := sub_pos.mpr F.yt
  have hm : F.z * F.h = F.y := by
    rw [Scale.z,Scale.y,Scale.h]
    have hs := F.sp
    field_simp
  rw [rate,one_div_div]
  field_simp
  linarith only [hm]

theorem z_eq : F.z = 1 / (1 / rate F + F.h) := by rw [← inverse,one_div_one_div]

theorem y_eq : F.y = 1 - 1 / (1 + rate F * F.h) := by
  have hm : F.z * F.h = F.y := by
    rw [Scale.z,Scale.y,Scale.h]
    have hs := F.sp
    field_simp
  rw [rate,div_mul_eq_mul_div,hm]
  have hy := sub_pos.mpr F.yt
  field_simp
  ring

namespace Trial

variable {F : Scale} (h : Trial F)
include h

theorem start : 1 / 2 < F.a + 2 * F.b := by linarith only [h.early,h.total]
theorem first : 1 / 8 < F.a := by linarith only [h.start,h.ba]
theorem second : F.b ≤ 1 / 2 := by linarith only [h.ba,h.ab]
theorem dp : 0 < F.δ := mul_pos F.yp h.gp

end Trial
end
end SPR.N9.ShortGap

