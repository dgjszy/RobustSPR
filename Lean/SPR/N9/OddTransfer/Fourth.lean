import SPR.N9.OddTransfer.Charge

/-!
# The lower odd root cannot be purchased twice

The fourth contact supplies a lower bound on u. The fifth gives
a strict affine upper bound on the very same u.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Twelve
variable (C : Chart)

theorem fourth_rate (hs : C.row = 6) (L : Twin.Pair) :
    C.probe * ((C.β - C.w) * (C.ν - C.w)) =
      (C.capture hs L).cash C.w * (C.oddScale * ((C.u - C.w) * (C.N - C.w))) := by
  apply mul_left_cancel₀ (C.lp false true).ne'
  rw [oddScale,mul_left_comm (C.lead false true) ((C.capture hs L).cash C.w),
    ← mul_assoc (C.lead false true) (C.lead false false / C.lead false true),
    mul_div_cancel₀ _ (C.lp false true).ne']
  exact (mul_left_comm _ _ _).trans (C.fourth_eq hs L)

def purchase := C.probe * ((C.x - C.w) * (C.γ - C.w))

theorem fourth_floor (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    C.purchase < (C.capture hs L).entry * (C.δ - C.w) * (C.u - C.w) := by
  let D := C.capture hs L
  have hx := C.ws.trans (C.sd.trans C.dx)
  have hg := hx.trans (C.xβ.trans (C.βk.trans C.kγ))
  have ht := mul_lt_mul (sub_lt_sub_right C.xβ C.w)
    (sub_le_sub_right C.γν.le C.w) (sub_pos.mpr hg) (sub_pos.mpr C.wβ).le
  refine ((mul_lt_mul_of_pos_left ht C.probe_pos).trans_eq (C.fourth_rate hs L)).trans_le ?_
  have hb : C.oddScale ≤ 1 := (C.odd_link hs h).lead
  have hu := sub_pos.mpr C.wu
  have hf := (mul_le_of_le_one_left (mul_pos hu (sub_pos.mpr C.wN)).le hb).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right C.Nδ.le C.w) hu.le)
  have hc := D.cash_falls (C.bc.trans C.cw) (C.ws.trans C.sd)
  rw [Frame.entry,← h.pay_b,mul_assoc,mul_comm (C.δ - C.w)]
  exact mul_le_mul hc hf (mul_pos C.oddScale_pos (mul_pos hu (sub_pos.mpr C.wN))).le
    (D.cash_pos D.bd').le

end
end SPR.N9.Pole44.Chart
