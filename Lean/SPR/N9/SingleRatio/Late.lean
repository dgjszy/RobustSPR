import SPR.N9.SingleRatio.Cross

/-!
# The charge at x and its two lower bounds

The first estimate uses the length ratio (I−X) / (V−X), evaluated
at the lower endpoint for X. The second cancels 1−sX against V−X
using sV < 1. That cancellation applies only to this charge.
-/

noncomputable section
namespace SPR.N9.SingleRatio
open SingleScale Dyadic SingleCalc WindowProof
variable {t : Layout} {i X x T prod : ℕ}

def unitCost (t : Layout) := t.premium * t.weight t.X

theorem interval (hx : val x ≤ t.X) (hi : val i ≤ t.I) (ht : t.T ≤ val T) :
    val (Dyadic.hi scale (divD (i - x) (T - x))) ≤ (t.I - t.X) / (t.V - t.X) := by
  have hh := t.VT.trans t.TI
  have hp := sub_pos.mpr t.XV
  apply lower_hi
  · rw [unit]
    exact (one_le_div hp).mpr (sub_le_sub hh.le le_rfl)
  apply down (div_pos (sub_pos.mpr t.XI) hp).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have hn := sub_nonneg.mpr t.XI.le
  have ha := diff_lower hi (le_refl (val x)) ((hx.trans t.XI.le))
  have hb := diff_upper (t.VT.le.trans ht) (le_refl (val x))
  linarith only [mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_left hb hn,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh.le)]

theorem first_late (hu : val prod ≤ unitCost t)
    (hx : val x ≤ t.X) (hi : val i ≤ t.I) (ht : t.T ≤ val T) :
    val (mulD prod (Dyadic.hi scale (divD (i - x) (T - x)))) ≤ t.xFee := by
  rw [Layout.xFee,Layout.paid,mul_div_assoc]
  exact prod_lower hu (interval hx hi ht)

theorem base_late (hu : val prod ≤ unitCost t) (hi : val i ≤ t.I) (hX : t.X ≤ val X) :
    val (divD (mulD prod (i - X)) X) ≤ t.baseFee :=
  ratio_lower (prod_lower hu (diff_lower hi hX t.XI.le)) hX t.Xp

theorem cancel (t : Layout) :
    t.premium * (t.I - t.X) * t.s * factor t.r t.c t.X / (1 - t.η * t.X) ≤ t.xFee := by
  have hc := sub_pos.mpr (cX t)
  have he := sub_pos.mpr ((mul_lt_mul_of_pos_right
    (t.eb.trans t.bc) t.Xp).trans (cX t))
  have hv := sub_pos.mpr t.XV
  have hr := sub_pos.mpr ((mul_lt_mul_of_pos_right
    (t.rb.trans t.bc) t.Xp).trans (cX t))
  have hh := mul_pos (mul_pos t.premium_pos (sub_pos.mpr t.XI)) hr
  rw [Layout.xFee,Layout.paid,Layout.weight,factor]
  field_simp
  rw [mul_comm t.c] at hc
  rw [mul_comm t.η] at he
  apply div_le_div_of_nonneg_right _ (mul_pos hc he).le
  linarith only [mul_pos hh (sub_pos.mpr (at_V t))]

end SPR.N9.SingleRatio
end
