import SPR.N9.FreeOptics.Distances

/-!
# The same even product is also bounded by the unspent late gap
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem raw_remainder :
    C.evenGap * (C.γ - C.i) - C.evenProduct ≤ C.evenRoom * (C.δ - C.Y) := by
  have he := C.evenAxis.price_nonneg
  rw [Width115.Axis.price_eq] at he
  replace he := sub_nonneg.mp (nonneg_of_mul_nonneg_right he C.evenAxis.gp)
  rw [Width115.Axis.rest,Width115.Axis.prod,C.even_gap_eq,C.even_room_eq] at he
  change C.evenGap * (C.evenAxis.γ - C.zero - (C.evenAxis.i - C.zero))-
    (C.evenAxis.ρ - C.zero - (C.evenAxis.α - C.zero)) * (C.evenAxis.π - C.zero - (C.evenAxis.α - C.zero)) ≤
    C.evenRoom * (C.evenAxis.δ - C.zero - (C.evenAxis.k - C.zero))
  simp only [sub_sub_sub_cancel_right]
  exact he

theorem late_product :
    C.evenProduct * (C.v - C.z) < (C.n - C.k - C.evenGap) * (C.q - C.k) * (C.q - C.z) := by
  have hp := C.product_prefix
  have hd := sub_pos.mpr C.iδ
  have hδ := C.γn.trans (C.nN.trans C.Nδ)
  have hr := sub_pos.mpr (C.Yγ.trans hδ)
  have ha : C.evenProduct * (C.γ - C.α) ≤ C.evenRoom * (C.δ - C.Y) * (C.δ - C.i) := by
    linarith only [hp,mul_le_mul_of_nonneg_right C.raw_remainder hd.le]
  have he : C.evenRoom < C.n - C.k - C.evenGap :=
    sub_lt_sub_right (sub_lt_sub C.γn C.kY) _
  have hb := mul_lt_mul he (sub_le_sub C.δq.le C.kY.le) hr (C.evenRoom_pos.trans he).le
  have hh := (mul_pos C.evenRoom_pos hr).trans hb
  exact ((mul_lt_mul_of_pos_left (sub_lt_sub C.vγ C.αz) C.evenProduct_pos).trans_le ha).trans
    (mul_lt_mul hb (sub_le_sub C.δq.le C.zi.le) hd hh.le)

theorem product_fee :
    C.evenProduct / (C.q - C.α) < min
      (C.evenGap * C.gainProduct / (C.q - C.z))
      ((C.n - C.k - C.evenGap) * (C.q - C.k) / (C.v - C.z)) := by
  have he := div_lt_div_of_pos_left C.evenProduct_pos (sub_pos.mpr C.zq)
    (sub_lt_sub_left C.αz C.q)
  refine he.trans (lt_min (div_lt_div_of_pos_right C.even_product_bound (sub_pos.mpr C.zq)) ?_)
  exact (div_lt_div_iff₀ (sub_pos.mpr C.zq) (sub_pos.mpr C.zv)).mpr C.late_product


end SPR.N9.FreePin.Layout
end
