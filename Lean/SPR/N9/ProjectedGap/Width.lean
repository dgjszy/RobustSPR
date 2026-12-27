import SPR.N9.GapCost.Combine

/-!
# A quadratic bound on the second real lower odd root

The two inequalities from the same ordinary width are used before
the third lower odd root is removed. All points in the conclusion
may then be translated by a common amount.
-/
namespace SPR.N9.ProjectedGap
noncomputable section

theorem room {ω η ξ K k s h : ℝ} (hw : 0 < ω) (he : ω < η) (hx : η < ξ)
    (hs : ξ < s) (hk : s < K) (hh : k < h)
    (ho : K + (ξ - η - ω) < k)
    (hp : ω * η < (ξ - η - ω) * (K - η - ω)) :
    (ξ - η) ^ 2 < (h - s) * (s - η + (ξ - η)) := by
  have ht := sub_pos.mpr hx
  have hy := sub_pos.mpr (hx.trans hs)
  have ha : (ξ - η) ^ 2 < (ξ - η - ω) * (K - η + (ξ - η)) := by
    linarith only [hp, mul_pos hw (sub_pos.mpr he)]
  have hm : ξ - η - ω < s - η + (ξ - η) := by linarith only [hw, hy]
  linarith only [ha, mul_pos (sub_pos.mpr hk) (sub_pos.mpr hm),
    mul_pos (sub_pos.mpr (ho.trans hh)) (add_pos hy ht)]

theorem limit {s η ξ h e : ℝ} (hs : η < s) (hx : η < ξ) (hh : s < h)
    (hc : (ξ - η) ^ 2 < (h - s) * (s - η + (ξ - η))) (he : η ≤ e)
    (hb : (h - s) * (s - η + (e - η)) ≤ (e - η) ^ 2) : ξ < e := by
  have hl : h - s < e - η := by
    by_contra! hn
    linarith only [hb, mul_pos (sub_pos.mpr hh) (sub_pos.mpr hs),
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr he)]
  by_contra! hn
  linarith only [hb, hc, mul_nonneg (sub_nonneg.mpr hn)
    (add_pos (sub_pos.mpr hx) (sub_pos.mpr hl)).le]

end
end SPR.N9.ProjectedGap

namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame
variable (C : Layout)

theorem lower_room :
    (C.ξ - C.η) ^ 2 < (C.h - C.s) * (C.s - C.η + (C.ξ - C.η)) := by
  obtain ⟨R, h⟩ := C.obtain_tail
  obtain ⟨L, _⟩ := h.compare
  have b := (Room115.odd_free C L).first_budget
  have ho := b.open₀
  have hp := b.shift
  simp only [Twelve.Frame.Fifth.lost, realFifth, moved] at ho hp
  have hy := C.ωr.trans (C.ra.trans (C.aρ.trans C.ρη))
  exact ProjectedGap.room C.origin hy C.ηξ C.left_s.2
    (C.su.trans (C.ui.trans C.iK)) C.kh
    (by linarith only [ho]) (by linarith only [hp])

end
end SPR.N9.FreePin.Layout
