import SPR.N9.SingleRatio.Floor
import SPR.N9.SingleBill.Amounts

/-!
# The common increasing factor on the two intervals
-/

noncomputable section
namespace SPR.N9.SingleRatio
open SingleScale Dyadic SingleCalc

def leading (x R c : ℕ) := divD (compD R x) (compU c x)
def factor (r c y : ℝ) := (1 - r * y) / (1 - c * y)

variable {t : Layout} {x R c : ℕ}

theorem increasing {r c x y : ℝ} (hr : r ≤ c) (hc : 0 ≤ c) (hx : x ≤ y)
    (hy : c * y < 1) : factor r c x ≤ factor r c y := by
  have hh := (mul_le_mul_of_nonneg_left hx hc).trans_lt hy
  rw [factor,factor,div_le_div_iff₀ (sub_pos.mpr hh) (sub_pos.mpr hy)]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx)]

theorem leading_le {y : ℝ} (hr : t.r ≤ val R) (hc : val c ≤ t.c)
    (hx : val x ≤ y) (hy : t.c * y < 1) :
    val (leading x R c) ≤ factor t.r t.c y := by
  have hh := (mul_le_mul_of_nonneg_left hx t.cp.le).trans_lt hy
  have hrc := t.rb.trans t.bc
  have hp := (mul_le_mul_of_nonneg_right hrc.le (nn x)).trans_lt hh
  refine le_trans ?_ (increasing hrc.le t.cp.le hx hy)
  exact ratio_lower (diff_lower unit.le (prod_upper hr le_rfl (nn _)) hp.le)
    (diff_upper unit.ge (prod_lower hc le_rfl)) (sub_pos.mpr hh)

theorem at_V (t : Layout) : t.s * t.V < 1 := by
  rw [Layout.V,mul_one_div]
  exact (div_lt_one t.vp').mpr t.sv

theorem at_X (t : Layout) : t.s * t.X < 1 :=
  (mul_lt_mul_of_pos_left t.XV t.sp).trans (at_V t)

theorem cV (t : Layout) : t.c * t.V < 1 :=
  (mul_lt_mul_of_pos_right t.cs t.Vp).trans (at_V t)

theorem cX (t : Layout) : t.c * t.X < 1 :=
  (mul_lt_mul_of_pos_right t.cs t.Xp).trans (at_X t)

theorem cross_unit (t : Layout) :
    t.cross = (1 - t.r * t.V) * (1 - t.s * t.V) / ((1 - t.c * t.V) * (1 - 1 * t.V)) := by
  have hp := t.vp'
  have hc := sub_pos.mpr (cV t)
  have hv : 0 < 1 - t.V := sub_pos.mpr ((div_lt_one hp).mpr t.vp)
  have hd := sub_pos.mpr t.cv
  have hf := sub_pos.mpr t.vp
  rw [one_mul,Layout.cross,div_mul_div_comm,div_eq_div_iff (mul_pos hd hf).ne'
    (mul_pos hc hv).ne',Layout.V]
  field_simp

theorem cross_factor (t : Layout) :
    t.cross = factor t.r t.c t.V * ((t.v - t.s) / (t.v - 1)) := by
  rw [Layout.cross,factor]
  congr 1
  rw [div_eq_div_iff (sub_pos.mpr t.cv).ne' (sub_pos.mpr (cV t)).ne',Layout.V]
  have hp := t.vp'
  field_simp

end SPR.N9.SingleRatio
end
