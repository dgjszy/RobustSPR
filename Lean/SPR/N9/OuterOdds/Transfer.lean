import SPR.N9.Origin115.Single

/-!
# Cost of the first late ratio on a whole secant

The first positive pair d, h can be replaced by x, h. All three
other contributions stay nonnegative.
-/
noncomputable section
namespace SPR.N9.OuterOdds
open Twelve Budget115

variable (D : Frame)

theorem first_rate {t v : ℝ} (ht : D.τ ≤ t) (hv : t < v) (hd : v < D.d) :
    (D.h-D.x) / ((D.h-D.τ)*(D.x-v)) ≤ D.rateSum t v := by
  have hh := D.dx.trans (D.xβ.trans D.βh)
  have hm := hh.trans (D.hm.trans D.mj)
  have hp := (Bill.down hv (hd.trans hm) (D.jδ.trans D.δl)).amount
  have hq := (Bill.down hv (hd.trans (D.dx.trans D.xβ)) (D.βk.trans D.kγ)).amount
  have hr := (Bill.down hv (hd.trans (hh.trans D.hν)) D.νδ).amount
  have hf := sub_pos.mpr D.dx
  have hu := sub_pos.mpr (hv.trans (hd.trans hh))
  have ha := sub_pos.mpr hd
  have hl : (D.h-D.x) / ((D.h-D.τ)*(D.x-v)) ≤ price t v D.h D.d := by
    rw [price, ← neg_sub D.h D.d, ← neg_sub D.d v, mul_neg, neg_div_neg_eq]
    exact div_le_div₀ (sub_pos.mpr hh).le (sub_le_sub_left D.dx.le _)
      (mul_pos hu ha) (mul_le_mul (sub_le_sub_left ht _) (sub_le_sub_right D.dx.le _) ha.le
        (sub_pos.mpr D.τh).le)
  unfold Frame.rateSum
  exact (((hl.trans (le_add_of_nonneg_right hp)).trans
    (le_add_of_nonneg_right hq)).trans (le_add_of_nonneg_right hr))

def benefit (D : Frame) := 1 + (D.b-D.τ) *
  ((D.h-D.x) / ((D.h-D.τ)*(D.x-D.b)))

theorem benefit_pos : 0 < benefit D := by
  have hh := sub_pos.mpr (D.xβ.trans D.βh)
  exact add_pos one_pos (mul_pos (sub_pos.mpr D.τb) (div_pos hh
    (mul_pos (sub_pos.mpr D.τh) (sub_pos.mpr D.bx))))

theorem early_spend (hp : D.FirstPart) :
    benefit D * D.short D.b < D.initial := by
  have ht := D.αp.trans D.ατ
  have hb := D.τb
  have hs : 0 < D.short D.b :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr (D.ra.trans D.ab'))
      (sub_pos.mpr (D.bc.trans D.cs))) (sub_pos.mpr (D.bc.trans D.cπ)))
      (mul_pos (ht.trans hb) (sub_pos.mpr D.bc))
  have he : D.short D.b < D.entry :=
    lt_mul_of_one_lt_right hs ((one_lt_div (sub_pos.mpr D.ηb)).mpr
      (sub_lt_sub_left D.ρη _))
  have hm : benefit D ≤ 1 + (D.b-D.τ)*D.rateSum D.τ D.b :=
    add_le_add_right (mul_le_mul_of_nonneg_left (first_rate D le_rfl hb D.bd')
      (sub_pos.mpr hb).le) _
  have hf : D.startBound < D.initial := mul_lt_of_lt_one_right D.initial_pos
    ((div_lt_one (sub_pos.mpr (D.τx.trans D.xγ))).mpr (sub_lt_self _ hp.even))
  exact ((mul_lt_mul_of_pos_left he (benefit_pos D)).trans_le (mul_le_mul_of_nonneg_right hm (hs.trans he).le)).trans
    (hp.price.trans hf)

end SPR.N9.OuterOdds
end
