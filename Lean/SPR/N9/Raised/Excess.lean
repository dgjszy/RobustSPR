import SPR.N9.Quiet.Close

/-!
# Moving the high root and the lower period by finite comparisons
-/
namespace SPR.N9.Plane.Data
noncomputable section

variable (P : Data)

def excess (H : ℝ) := P.qi * (P.q + P.b * H * P.Y) / (P.q + H) - (P.q + H)
def boundH := max (1 / 2) P.b
def smallB := min (1 / 2) P.b
def widthQ := 1 + 2 * P.q
def bonus := P.smallB * (P.qi * P.Y - 1) / P.widthQ
def upperH := (P.q + P.qi * P.b * P.Y) / P.widthQ

theorem hbase : 0 < P.boundH := P.bp.trans_le (le_max_right _ _)
theorem smallBp : 0 < P.smallB := lt_min (by norm_num) P.bp
theorem widp : 0 < P.widthQ := add_pos one_pos (mul_pos (by norm_num) P.qp)

theorem excess_eq : P.excess P.h = P.allowance P.q := by
  rw [excess,allowance,← P.toll_eq,toll,qi]
  have h := add_pos P.qp P.hp
  field_simp

theorem excess_half : P.excess (1 / 2) = (P.qi * P.b * P.Y - 1 / 2) / P.widthQ := by
  have h := P.qp
  rw [excess,qi,widthQ]
  field_simp
  ring

theorem excess_diag : P.excess P.b =
    P.q * (1 - P.b) ^ 2 / (P.q + P.b) -
    P.qi * (1 - P.Y) * (P.b ^ 2 / (P.q + P.b)) := by
  rw [excess,qi]
  have h := add_pos P.qp P.bp
  field_simp
  ring

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem base_lt : P.boundH < P.h := max_lt g.high P.bh

theorem excess_lt {x : ℝ} (hx : 0 < x) (hh : x < P.h) : P.excess P.h < P.excess x := by
  have he := (mul_lt_of_lt_one_left P.Yp P.b1).trans g.Y1
  rw [excess,excess]
  apply sub_lt_sub _ (add_lt_add_right hh _)
  rw [div_lt_div_iff₀ (add_pos P.qp P.hp) (add_pos P.qp hx)]
  linarith only [mul_pos (mul_pos P.qip P.qp) (mul_pos (sub_pos.mpr he) (sub_pos.mpr hh))]

theorem diag_bound (h : 1 / 2 ≤ P.b) :
    P.excess P.b ≤ 1 / 2 * (P.qi * P.Y - 1) / P.widthQ := by
  have hh := add_pos P.qp P.bp
  have he := P.widp
  have hu : (1 - P.b) ^ 2 / (P.q + P.b) ≤ (1 / 2) / P.widthQ := by
    rw [div_le_div_iff₀ hh he]
    have hw : (1 - P.b) ^ 2 ≤ 1 / 4 := by nlinarith only [P.b1,h]
    unfold widthQ
    linarith only [h,mul_le_mul_of_nonneg_right hw he.le,hw,
      mul_le_mul_of_nonneg_right hw P.qp.le]
  have hl : (1 / 2) / P.widthQ ≤ P.b ^ 2 / (P.q + P.b) := by
    rw [div_le_div_iff₀ he hh,widthQ]
    have hw : 1 / 4 ≤ P.b ^ 2 := by nlinarith only [h]
    linarith only [mul_le_mul_of_nonneg_right hw P.qp.le,mul_nonneg
      (sub_nonneg.mpr h) P.bp.le]
  rw [P.excess_diag, mul_div_assoc]
  have ht : 1 / 2 * (P.qi * P.Y - 1) / P.widthQ =
      P.q * (1 / 2 / P.widthQ) - P.qi * (1 - P.Y) * (1 / 2 / P.widthQ) := by
    unfold qi; ring
  rw [ht]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hu P.qp.le)
    (mul_le_mul_of_nonneg_left hl (mul_pos P.qip (sub_pos.mpr g.Y1)).le)
end Ridge
end
end SPR.N9.Plane.Data
