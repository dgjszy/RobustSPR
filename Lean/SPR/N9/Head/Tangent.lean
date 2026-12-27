import SPR.N9.Head.Reading
import SPR.N9.Envelope.Cap

/-!
# Recovering the early bound from the original two double zeros

The third cubic factor j cancels exactly. The gap from d to γ
is retained in the price inequality.
-/

namespace SPR.N9.Head.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem adj : L.Q - -(L.D.P false * L.W) = L.D.Q true true := by
  simp only [Q,W,Data.Q,Data.W]
  ring

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem tangent :
    ∃ s w, 0 ≤ s ∧ w = s + 2*L.drop L.u + 2*L.drop L.v + L.drop L.γ - (1-L.B) - L.drop L.d ∧
    (L.b-L.a)*L.slope p = w*L.R p L.a ∧
    (1+s)*(L.B*(1-L.drop L.d))*L.R p L.a ≤ L.m*(L.m*(1-L.drop L.γ))*L.R p L.b := by
  obtain ⟨v,w,hv,hw,hr⟩ := h.read
  obtain ⟨z,s,hd,hg⟩ := Tangent.width (L.valid.widths false) L.low.pos L.ab
    (L.valid.pos false _ L.low.pos)
  have ha := hr.agree (L.cubic.mul hd).neg (m := 8)
    (by rw [L.adj]; exact L.valid.sheet true true) L.low.pos
    (by rw [L.adj]; exact L.low.zero true true (by decide) (by decide))
    (by rw [L.adj]; exact L.high.zero true true (by decide) (by decide))
  refine ⟨s,w,hg.nonneg,by linarith only [ha.2],hw,?_⟩
  have hj := sub_pos.mpr (L.drop_lt (L.bγ.trans L.γj))
  have he : L.B*(1-L.drop L.d)*z = L.m*(L.m*(1-L.drop L.γ))*v := by
    apply (mul_right_cancel₀ hj.ne')
    linarith only [ha.1]
  have hp := mul_pos L.B_pos (sub_pos.mpr (L.drop_lt L.bd))
  have hz : 1 + s ≤ z := by simpa using hg.paid
  rw [hv,← mul_assoc _ v _,← he,mul_comm (1+s)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hp.le) h.at_origin.le

theorem cap :
    L.R p L.c < (1+4*L.m)*p.coeff 4*(L.c-L.a)^2 := by
  obtain ⟨s,w,hs,hw,htan,hsec⟩ := h.tangent
  exact Envelope.cap h.sheet.degree h.top_pos.le
    (h.sheet.nonneg L.γ (L.valid.zpos true true 2).le)
    L.ab L.bc L.cx.le L.xy L.yγ L.γj.le h.falling h.at_origin L.B_lt L.unit
    (L.drop_pos L.bu) (L.drop_lt L.bu) (L.drop_pos L.bv) (L.drop_lt L.bv)
    (L.drop_anti L.bv (L.vx.trans (L.xy.trans L.yd)))
    (L.drop_pos L.bγ) (L.drop_anti L.bd L.dγ) rfl L.first_price hs hw htan hsec

end Residual

end
end SPR.N9.Head.Layout

