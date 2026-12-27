import Mathlib.Tactic

/-!
# Dimensionless window for the two upper-corner comparisons
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

/-- The two rows when the residual intercept is small and the third
row for a large intercept. M denotes the actual last node minus one. -/
inductive Range (a J M T z f : ℝ) : Prop
  | mild (hf : f = 7/5) (hj : 7/5*(1+a) ≤ 1+J) (hm : 7/4*(1+a) ≤ 1+M)
      (ht : 4+2*a ≤ T)
  | sharp (hf : f = 2) (hj : 2*(1+a) ≤ 1+J) (hm : 5/2*(1+a) ≤ 1+M)
      (ht : 2 ≤ T)
  | far (hf : f = 1) (ha : 7/10 ≤ a) (hz : z ≤ 1/2) (ht : 4+2*a ≤ T)

structure Window where
  a : ℝ
  J : ℝ
  M : ℝ
  O : ℝ
  P : ℝ
  Z : ℝ
  T : ℝ
  z : ℝ
  f : ℝ
  Y : ℝ
  ap : 0 < a
  aj : a < J
  jm : J < M
  om : O < M
  op : O ≤ P
  jp : J < P
  mz : M < Z
  zp : 0 < z
  z1 : z ≤ 1
  width : 1-z < a^2
  span : a+2*(1-z) < z*O
  upper : z*O ≤ 2*a+4*a^2
  product : Y*O = P*Z
  bound : Y ≤ z*T+65/64+a
  branches : Range a J M T z f

def base (a J M T z P Z r : ℝ) :=
  z * (1 - r) * T - (1 - z * (1 - r)) * (P + Z) + 2 * (J + M) - (1 + z * (1 - r)) * (2 * a) -
      3 + z * (1 - r)

namespace Window

variable (W : Window)

def R := 1/(W.f*(1+W.M))
def H := 1+W.J+2*W.M
def L := W.H-W.O
def s := W.z-(1+W.z)*W.R
def x := W.P-W.O
def v := W.Z-W.O
def b := W.x*W.v/W.O

theorem op' : W.a < W.O := by
  have ho := pos_of_mul_pos_right (W.ap.trans ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (sub_nonneg.mpr W.z1))).trans_lt W.span)) W.zp.le
  linarith only [W.span,W.z1,mul_le_of_le_one_left ho.le W.z1]

theorem po : 0 < W.O := W.ap.trans W.op'
theorem pj : 0 < W.J := W.ap.trans W.aj
theorem pm : 0 < W.M := W.pj.trans W.jm
theorem pf : 1 ≤ W.f := by cases W.branches <;> linarith
theorem rp : 0 < W.R :=
  one_div_pos.mpr (mul_pos (zero_lt_one.trans_le W.pf) (add_pos zero_lt_one W.pm))
theorem r1 : W.R < 1 := (div_lt_one (mul_pos (zero_lt_one.trans_le W.pf)
  (add_pos zero_lt_one W.pm))).mpr (one_lt_mul_of_le_of_lt W.pf (lt_add_of_pos_right _ W.pm))

end Window

end
end SPR.N8.Triple
