import SPR.N9.GapCost.Eliminate

/-!
# The full gain threshold on the actual fourth-band pair
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open GapRatio GapCost Terminal Terminal.Frame
variable (C : Layout)

def pairGain := gain C.r C.s C.c C.ξ C.v
def pairDiscount := discount C.r C.c C.ξ C.v
def pairCost := tail C.h C.Y C.d C.v
def pairRad := (C.h - C.d) * (C.Y - C.d) / (C.d - C.v)
def pairRebate := rebate (C.d - C.s) C.pairRad

theorem early_order : C.r < C.c ∧ C.r < C.ξ :=
  ⟨C.ra.trans (C.aρ.trans C.ρc),C.ra.trans (C.aρ.trans (C.ρη.trans C.ηξ))⟩

theorem pair_pos : 0 < C.pairGain :=
  gain_pos (C.early_order.1.trans C.left_s.1) C.left_s.1 C.left_s.2
    (C.su.trans (C.ui.trans (C.iK.trans C.Kv)))

theorem pairCost_pos : 0 < C.pairCost :=
  tp (C.dx.trans (C.xk.trans C.kh)) (C.dx.trans (C.xk.trans C.kY)) C.vd

theorem pair_discount_lt : C.pairDiscount < 1 := by
  have hv := C.su.trans (C.ui.trans (C.iK.trans C.Kv))
  have hp := C.early_order.1.trans (C.left_s.1.trans hv)
  exact sub_lt_self _ (div_pos (mul_pos (sub_pos.mpr C.early_order.1)
    (sub_pos.mpr C.early_order.2)) (sq_pos_of_pos (sub_pos.mpr hp)))

/-- The earlier pin is absent from both sides. -/
theorem pair_threshold :
    (1 - C.pairGain * C.pairDiscount) * C.pairCost < C.pairRebate := by
  have huv := C.ui.trans (C.iK.trans C.Kv)
  exact erased C.su huv C.vd (C.dx.trans (C.xk.trans C.kh)) (C.dx.trans (C.xk.trans C.kY))
    (gain_pos (C.early_order.1.trans C.left_s.1) C.left_s.1 C.left_s.2 C.su)
    C.gain_falls (inverse C.early_order.1 C.left_s.1 C.early_order.2 C.left_s.2 C.su huv)

theorem gain_bill : C.pairCost - C.pairRebate < C.pairGain * C.pairCost := by
  have ht := mul_lt_of_lt_one_right C.pair_pos C.pair_discount_lt
  linarith only [C.pair_threshold,mul_lt_mul_of_pos_right ht C.pairCost_pos]

/-- A large late product forces the gain strictly above one, even at equality. -/
theorem full_gain (h : (C.d - C.s) * (C.d - C.v) ≤ (C.h - C.d) * (C.Y - C.d)) :
    1 < C.pairGain * C.pairDiscount ∧ 1 < C.pairGain := by
  have hm : C.d - C.s ≤ C.pairRad := (le_div_iff₀ (sub_pos.mpr C.vd)).mpr h
  have ht := C.pair_threshold
  rw [pairRebate, rebate_zero hm] at ht
  have hp := sub_neg.mp (neg_of_mul_neg_left ht C.pairCost_pos.le)
  exact ⟨hp,hp.trans (mul_lt_of_lt_one_right C.pair_pos C.pair_discount_lt)⟩

end
end SPR.N9.FreePin.Layout
