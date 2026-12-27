import SPR.N9.ProjectedGap.Price
import SPR.N9.ProjectedGap.Window
import SPR.N9.GapCost.Combine

/-!
# Width and pole terms eliminated on the two actual free-pin charts
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame GapRatio ProjectedGap

variable (C : Layout)

/-- Product of the four early ratios, with distances taken from the first pin. -/
def frontWeight := (C.η - C.z) / (C.a - C.z) * ((C.π - C.z) / (C.b - C.z)) *
  ((C.ρ - C.z) / (C.a - C.z) * ((C.c - C.z) / (C.b - C.z)))

def lastReach := reach C.frontWeight (C.q - C.z) (C.x - C.z)

theorem reach_bound :
    0 < (C.q - C.z) - C.frontWeight * (C.q - C.x) ∧ C.q - C.z < C.lastReach ∧
    C.lastReach * (C.d - C.v) < (C.d - C.z) * (C.x - C.v) := by
  obtain ⟨R, h⟩ := C.obtain_tail
  obtain ⟨L, hv, he⟩ := h.compare
  have hc := (C.realFifth L).fixed_window hv (sub_lt_sub_right C.ny C.ω)
    (sub_lt_sub_right C.jp C.ω) (sub_lt_sub_right C.pq C.ω) (C.tail_ratio h he)
  have hg := (C.moved L).earlyWeight_gt
  have hi := sub_pos.mpr (C.zr.trans
    (C.early_order.1.trans (C.strictCS.trans (C.su.trans C.ui))))
  have ht := lift hi (sub_lt_sub_right (C.iK.trans C.Kv) C.z) (sub_lt_sub_right C.vd C.z)
    (sub_lt_sub_right C.dx C.z)
    (sub_lt_sub_right (C.xk.trans (C.kh.trans (C.hn.trans (C.ny.trans (C.yj.trans
      (C.jp.trans C.pq)))))) C.z) hg
  simp only [Twelve.Frame.earlyWeight, Twelve.Frame.window, Twelve.Frame.latePenalty,
    moved, sub_sub_sub_cancel_right] at hc ht
  unfold lastReach frontWeight
  simp only [sub_sub_sub_cancel_right]
  exact ht hc

/-- A cut involving neither of the two intervening roots, the earlier
fourth-cell contact, nor any root of the lower even block. -/
theorem projected_bill :
    Real.sqrt 3 / 2 * (C.lastReach * (C.h - C.v) -
      loss (C.d - C.z) (C.s - C.z) (C.h - C.z) C.lastReach) <
        C.paidMass * (C.h - C.z) * (C.x - C.z) := by
  obtain ⟨R, h⟩ := C.obtain_tail
  obtain ⟨L, hv, _⟩ := h.compare
  have hz := sub_pos.mpr (C.zr.trans
    (C.early_order.1.trans (C.strictCS.trans (C.su.trans (C.ui.trans (C.iK.trans C.Kv))))))
  have ht := projected (T := C.lastReach) (M := C.paidMass) (S := C.s - C.z)
    hz (sub_lt_sub_right C.vd C.z) (sub_lt_sub_right C.dx C.z)
    (sub_lt_sub_right (C.xk.trans C.kY) C.z) (sub_lt_sub_right (C.xk.trans C.kh) C.z)
  have he := C.reach_bound.2.2
  have hg := C.price_without_lower hv
  unfold pairCost pairRebate pairRad tail at hg
  simp only [sub_sub_sub_cancel_right] at ht he hg ⊢
  exact ht he hg

end
end SPR.N9.FreePin.Layout
