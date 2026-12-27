import SPR.N8.Triple.Upper
import SPR.N8.Tail66.Width

/-!
# The true upper cubic is strictly smaller in amplitude than the interpolant
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five

namespace Upper

variable {B : Data} (A : Upper B)

def g := -(B.H.coeff 3+B.D.coeff 3)
theorem gp (B : Data) : 0 < g (B := B) := neg_pos.mpr B.upper
theorem amp (I : Interp B) : g (B := B) < I.ω*I.ζ := by
  unfold g
  rw [Tail66.cubic I]
  linarith only [I.rise.pos]

theorem rootValue :
    ∃ f i n, B.r < f ∧ f < A.b ∧ B.u < i ∧ i < B.v ∧ B.m < n ∧ n < B.p ∧
      corner B B.r = B.γ * B.T B.r * (g (B := B)*((f-B.r)*(i-B.r)*(n-B.r))) := by
  have h := (Form.poly B.hd).add (Form.poly B.dd)
  obtain ⟨f,ha,hb,hf⟩ := h.down (B.ac.trans A.cb)
    (add_pos B.ha (B.dw.pos _ B.apos)) A.hb
  obtain ⟨i,hu,hv,hi⟩ := h.root B.uv B.hu B.hv
  obtain ⟨n,hm,hp,hn⟩ := h.down B.mp A.hm B.hp
  have he := h.cubic hf hi hn (hb.trans (A.bu.trans hu)) (hv.trans (B.vm.trans hm)) B.r
  refine ⟨f,i,n,B.ra.trans ha,hb,hu,hv,hm,hp,?_⟩
  rw [A.hr]
  congr 1
  unfold g
  linarith only [he]

end Upper

end
end SPR.N8.Triple
