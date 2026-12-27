import SPR.N9.FreeTable.Clearing

/-!
# Two positive sides of the strict intercept inequality
-/

noncomputable section
namespace SPR.N9.FreeGap

open FreeTable

/-- Root distances with the two positive masses at a chosen intersection. -/
structure Data where
  n : ℝ
  D : ℝ
  L : ℝ
  g : ℝ
  E : ℝ
  ν : ℝ
  R : ℝ
  S : ℝ
  j : ℝ
  np : 0 < n
  dp : 0 < D
  dl : D < L
  gp : 0 < g
  rp : 0 < R
  sp : 0 < S
  jp : 0 < j
  sr : S - R = 1 / n - j * D
  right : S * (L + g) = (E + L) * (1 - ν * g)

namespace Data
variable (B : Data)

def left (κ : ℝ) := B.R * B.L * (1 - κ * B.g) / (B.D + B.g)
def rightCost (κ : ℝ) := B.S * B.g * (1 + κ * B.L) / (B.L - B.D)
def tax := (B.L + B.g) * B.j

def Strict (κ : ℝ) :=
  Real.sqrt (B.rightCost κ) + Real.sqrt B.tax < Real.sqrt (B.left κ)

theorem lp : 0 < B.L := B.dp.trans B.dl
theorem margin : 0 < B.L - B.D := sub_pos.mpr B.dl
theorem total : 0 < B.D + B.g := add_pos B.dp B.gp
theorem taxp : 0 < B.tax := mul_pos (add_pos B.lp B.gp) B.jp

theorem mono {κ K : ℝ} (hl : κ ≤ K) (h : B.Strict K) : B.Strict κ := by
  have h₁ := mul_pos B.rp B.lp
  have h₂ := mul_pos B.sp B.gp
  have hg := B.gp
  have hp := B.lp
  have ht := B.total
  have hm := B.margin
  have ha : B.rightCost κ ≤ B.rightCost K := by unfold rightCost; gcongr
  have hb : B.left K ≤ B.left κ := by unfold left; gcongr
  exact lt_of_le_of_lt (add_le_add (Real.sqrt_le_sqrt ha) le_rfl)
    (lt_of_lt_of_le h (Real.sqrt_le_sqrt hb))

theorem strict_deficit {κ : ℝ} (hk : 0 ≤ κ) (h : B.Strict κ) :
    2 * Real.sqrt (B.rightCost κ * B.tax) < B.left κ - B.rightCost κ - B.tax := by
  have hj := mul_pos (mul_pos B.sp B.gp)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk B.lp.le))
  have hd : 0 < B.rightCost κ := div_pos hj B.margin
  have hh : 0 < B.left κ :=
    Real.sqrt_pos.mp (lt_of_le_of_lt (by positivity : 0 ≤
      Real.sqrt (B.rightCost κ) + Real.sqrt B.tax) h)
  have hs := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [add_sq,Real.sq_sqrt hd.le,Real.sq_sqrt B.taxp.le,Real.sq_sqrt hh.le] at hs
  rw [Real.sqrt_mul hd.le]
  linarith only [hs]

end Data

end SPR.N9.FreeGap
end
