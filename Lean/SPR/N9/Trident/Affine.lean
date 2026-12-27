import SPR.N9.Trident.Upper
import SPR.N9.Spaced.Weights

/-!
# Leaving the fourth factor affine at the first true root
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Upper

variable {B : Data} (A : Upper B)


def g := -(B.H.coeff 3 + B.D.coeff 4)

theorem gp (B : Data) : 0 < g (B := B) := neg_pos.mpr B.upper

theorem amp (I : Interp B) : g (B := B) < I.ω * I.ζ := by
  unfold g
  rw [Spaced.top I]
  linarith only [I.rise.pos]

def high (B : Data) (t : ℝ) := t * B.H.eval t + B.D.eval t

theorem roots :
    ∃ f i n w, B.r < f ∧ f < A.b ∧ B.u < i ∧ i < B.v ∧ B.m < n ∧ n < B.p ∧ 0 < w ∧
      ∀ t, high B t = (f - t) * (i - t) * (n - t) * (g (B := B) * t + w) := by
  have h : Form 4 (B.H.coeff 3 + B.D.coeff 4) (high B) := by
    simpa only [high,sub_zero,one_mul] using!
      (((Form.linear 0).mul (Form.poly B.hd)).add (Form.poly B.dw.degree))
  obtain ⟨f,ha,hb,hf⟩ := h.down (B.ac.trans A.cb)
    (add_pos (mul_pos B.apos B.ha) (B.dw.pos _ B.apos)) A.hb
  obtain ⟨i,hu,hv,hi⟩ := h.root B.uv B.hu B.hv
  obtain ⟨n,hm,hp,hn⟩ := h.down B.mp A.hm B.hp
  obtain ⟨L,hl,he⟩ := Form.three (n := 1) h hf hi hn
    (hb.trans (A.bu.trans hu)) (hv.trans (B.vm.trans hm))
  have hg (t : ℝ) : high B t = (f - t) * (i - t) * (n - t) * (g (B := B) * t + (-L 0)) := by
    rw [he,hl.affine,g]
    ring
  refine ⟨f,i,n,-L 0,B.ra.trans ha,hb,hu,hv,hm,hp,?_,hg⟩
  have ht := hg 0
  simp only [high,zero_mul,zero_add,sub_zero,mul_zero] at ht
  exact pos_of_mul_pos_right (ht ▸ B.d0) (mul_pos (mul_pos (B.apos.trans ha)
    (B.upos.trans hu)) ((B.vpos.trans B.vm).trans hm)).le

end Upper

end
end SPR.N9.Trident

