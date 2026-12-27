import SPR.N9.Middle.Cells

/-!
# Cover the slanted region by three closed charts
-/
namespace SPR.N9.Middle
noncomputable section

structure Region (x B u m r : ℝ) : Prop where
  hx : LowJet.Unit x
  hb : LowJet.Unit B
  hu : 0 < u
  hm : 0 < m
  hm1 : m < 1
  hr : LowJet.Unit r
  edge : u < 1 + (2 - 4 * m) * B

variable {x B u m r : ℝ} (H : Region x B u m r)
include H

theorem Region.first (h : m ≤ 1 / 2) : Pass x B u m r 2 1 := by
  have hp : 0 < 3 - 4 * m := by linarith
  have ht : u ≤ 3 - 4 * m := by
    linarith only [H.edge,mul_nonneg (show 0 ≤ 2 - 4 * m by linarith only [h])
      (sub_nonneg.mpr H.hb.2)]
  exact cell0 ⟨H.hx,H.hb,⟨(div_pos H.hu hp).le,(div_le_one hp).mpr ht⟩,
    ⟨by linarith only [H.hm],by linarith only [h]⟩,H.hr⟩ (mul_div_cancel₀ u hp.ne')

theorem Region.last (h : 1 / 2 ≤ m) : Pass x B u m r 1 m := by
  have ht : u ≤ 1 := by
    linarith only [H.edge,mul_nonpos_of_nonpos_of_nonneg
      (show 2 - 4 * m ≤ 0 by linarith only [h]) H.hb.1]
  by_cases hm : m ≤ 3 / 4
  · exact cell1 ⟨H.hx,H.hb,⟨H.hu.le,ht⟩,
      ⟨by linarith only [h],by linarith only [hm]⟩,H.hr⟩
  have hp : 0 < 5 - 4 * m := by linarith only [H.hm1]
  have hb : B * 2 ≤ 5 - 4 * m := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * m - 2 by linarith only [hm])
    linarith only [H.edge,H.hu,
      mul_nonneg (show 0 ≤ m - 3 / 4 by linarith only [hm]) (sub_nonneg.mpr H.hm1.le)]
  exact cell2 ⟨H.hx,⟨div_nonneg (by linarith only [H.hb.1]) hp.le,(div_le_one hp).mpr hb⟩,
    ⟨H.hu.le,ht⟩,⟨by linarith only [hm],by linarith only [H.hm1]⟩,H.hr⟩
    (mul_div_cancel₀ _ hp.ne')

end
end SPR.N9.Middle
