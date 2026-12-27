import SPR.N8.Raw11.Late

/-!
# Comparing the far factors of the two upper - even contacts
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)
def J (t : ℝ) := (t - B.r) * (B.s - t) * (B.π - t) / (t * (B.c - t))
def farJ (t : ℝ) := (B.h - t) / (B.d - t) * ((B.l - t) / (B.j - t))*
    ((B.γ - t) / (B.k - t)) * ((B.δ - t) / (B.n - t))

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)
include H

theorem farJ_pos {t : ℝ} (ht : t < B.i) : 0 < B.farJ t :=
  mul_pos (mul_pos (mul_pos
    (div_pos (sub_pos.mpr (ht.trans H.ih)) (sub_pos.mpr (ht.trans H.id')))
    (div_pos (sub_pos.mpr (ht.trans H.il)) (sub_pos.mpr (ht.trans H.ij))))
    (div_pos (sub_pos.mpr (ht.trans H.iγ)) (sub_pos.mpr (ht.trans H.ik))))
    (div_pos (sub_pos.mpr (ht.trans H.iδ)) (sub_pos.mpr (ht.trans H.in')))

theorem farJ_lt : B.farJ B.a < B.farJ B.b := by
  have ha := late_pair H.ab (H.bi.trans H.id') H.dh
  have hb := late_pair H.ab (H.bi.trans H.ij) H.jl
  have hc := late_pair H.ab (H.bi.trans H.ik) (H.kY.trans H.Yg)
  have hd := late_pair H.ab (H.bi.trans H.in') H.nδ
  have h₁ := div_pos (sub_pos.mpr (H.ai.trans H.ih)) (sub_pos.mpr (H.ai.trans H.id'))
  have h₂ := div_pos (sub_pos.mpr (H.ai.trans H.il)) (sub_pos.mpr (H.ai.trans H.ij))
  have h₃ := div_pos (sub_pos.mpr (H.ai.trans H.iγ)) (sub_pos.mpr (H.ai.trans H.ik))
  have h₄ := div_pos (sub_pos.mpr (H.bi.trans H.iδ)) (sub_pos.mpr (H.bi.trans H.in'))
  have h₅ := mul_lt_mul_of_pos ha hb h₁ (h₂.trans hb)
  have h₆ := mul_lt_mul_of_pos h₅ hc (mul_pos h₁ h₂) (h₃.trans hc)
  exact mul_lt_mul_of_pos h₆ hd (mul_pos (mul_pos h₁ h₂) h₃) h₄

theorem contact_J {t : ℝ} (ht : 0 < t) (hc : t < B.c) (hz : B.P t = 0) :
    (B.η - t) * B.g = (B.ρ - t) * (B.J t * B.farJ t) := by
  have hi := hc.trans H.ci
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_pos.mpr (hi.trans H.id')
  have h₃ := sub_pos.mpr (hi.trans H.ij)
  have h₄ := sub_pos.mpr (hi.trans H.ik)
  have h₅ := sub_pos.mpr (hi.trans H.in')
  unfold Frame.P Frame.X Frame.F Frame.C Frame.minus at hz
  unfold Frame.J Frame.farJ
  field_simp
  linarith only [hz]

end Valid

end
end SPR.N8.Data33
