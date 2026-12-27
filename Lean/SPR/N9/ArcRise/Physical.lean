import SPR.N9.ArcRise.Ratio
import SPR.N9.ArcPair.Physical

/-!
# The stronger cross-ratio comparison on the original last two contacts
-/
namespace SPR.N9.Terminal.Frame
noncomputable section
open Shift ArcPair
variable (C : Frame)

/-- Value of the linear part at the last cubic root in the translated chart. -/
def offsetJ := C.j - C.d + C.s - C.c + C.r

theorem offsetJ_pos : 0 < C.offsetJ := by
  have h : C.c < C.s := sub_lt_sub_right
    (C.ok.mono 3 4 (by decide) (by decide) (by decide)) _
  unfold offsetJ
  linarith only [C.dj, h, C.origin.trans C.ωr]

/-- Strict obstruction retaining all seven weak roots and the true third upper root. -/
theorem arc_bill :
    0 < ArcRise.bill (C.l - C.j) C.offsetJ (C.j - C.h)
      (C.j - C.γ) (C.p - C.j) (C.q - C.j) := by
  have hr := C.origin.trans C.ωr
  have hc : C.r < C.c := sub_lt_sub_right
    (C.ok.mono 2 3 (by decide) (by decide) (by decide)) _
  have hs : C.c < C.s := sub_lt_sub_right
    (C.ok.mono 3 4 (by decide) (by decide) (by decide)) _
  have hd : C.s < C.d := sub_lt_sub_right
    (C.ok.mono 4 5 (by decide) (by decide) (by decide)) _
  have hk : C.π < C.K := sub_lt_sub_right (C.ok.bands true true false false 1 2 (by decide)) _
  have hp := C.dj.trans C.jp
  have hq := C.pN.trans (C.Nδ.trans C.δq)
  obtain ⟨h₁, h₂⟩ := C.arc_contacts
  unfold arcDifference at h₁ h₂
  have ha := sub_pos.mpr C.jp
  have hb := sub_pos.mpr (C.jp.trans hq)
  apply ArcRise.cross ha (sub_lt_sub_right hq _)
  apply ArcRise.compare
    (div_pos (mul_pos C.lop (C.lead_pos false false)) (mul_pos C.hp (C.lead_pos true true)))
    C.pN C.Nδ C.δq (weak_support hr hc hs hd hp hq)
    (lower_support (C.ρη.trans C.ηξ) C.ξπ hk (C.Kv.trans (C.vd.trans hp)) hq)
    h₁ h₂ (add_pos C.offsetJ_pos ha) (add_pos C.offsetJ_pos hb)
  unfold offsetJ
  linarith only [ArcRise.weak_rise hr hc hs hd hp hq]

end
end SPR.N9.Terminal.Frame
