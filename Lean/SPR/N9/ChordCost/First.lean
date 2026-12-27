import SPR.N9.ChordCost.Balance

/-!
# Two strict signs with a single proportionality factor
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 SPR.N9.Chord12
variable (D : Frame)

def unitCost := D.g*D.early D.x

theorem unit_pos : 0 < D.unitCost := mul_pos D.gp D.early_min.pos

theorem over_cost {t : ℝ} (hf : D.low t < 0) (ha : t ≠ D.a) (hb : t ≠ D.b)
    (hm : t < D.m) (hg : t < D.γ) (hr : D.α < t)
    (he : D.early D.x ≤ D.early t) (h : D.comparison t < 0) :
    D.unitCost * D.late t < test D.L D.m t := by
  have hd : D.denom t < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hb)))
      (sub_pos.mpr hm)
  rw [← D.balance hf.ne ha hb hm] at h
  have hp := sub_pos.mp (pos_of_mul_neg_right h hd.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he D.gp.le)
    (D.sign_price hr hg hm).le) hp

namespace Live
variable {D} (h : D.Live)
include h

theorem high_first : D.unitCost * D.late D.τ < test D.L D.m D.τ :=
  D.over_cost D.low_τ D.τa.ne D.τb.ne (D.τx.trans (D.xz.trans D.zm)) (D.τx.trans D.xγ)
    D.ατ D.early_min.early h.mark_τ

theorem low_middle : test D.L D.m D.x < D.unitCost * D.late D.x := by
  have hm := D.xz.trans D.zm
  have hd : 0 < D.denom D.x :=
    mul_pos (mul_pos (mul_pos D.low_x (sq_pos_of_pos (sub_pos.mpr D.ax)))
      (sq_pos_of_pos (sub_pos.mpr D.bx))) (sub_pos.mpr hm)
  have he := h.mark_x
  rw [← D.balance D.low_x.ne' D.ax.ne' D.bx.ne' hm] at he
  exact sub_neg.mp (neg_of_mul_neg_right he hd.le)
end Live

end
end SPR.N9.Twelve.Frame
