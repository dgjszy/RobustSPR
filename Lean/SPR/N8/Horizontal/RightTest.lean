import SPR.N8.Horizontal.Blend
import SPR.N8.Horizontal.Bounds

/-!
# Covering the optimized right frequency without discretizing it
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem right_ok : right b = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [right,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨hd,hc⟩ := he
  let q : Fr := 1/(2-(b 3).lo)
  let t := val q
  obtain ⟨μ,hp,ht,hl,hu⟩ := F.moving
  have hf := exact_val q hd
  have ht₁ : 0 ≤ t := hf.1.nn
  have ht₂ : t ≤ μ := le_trans
    (below (l1.div (h2.sub h.wl (by linarith only [F.wt]))
      (sub_pos.mpr (by linarith only [F.wt]))) hd) hl
  have h₁ := ht₂.trans ht.le
  obtain ⟨X,Y,hx,hy,hs,hv⟩ := line ht₂ ht.le
  have ha := h1.sub (h.wl.mul hf.1) ((mul_le_of_le_one_right F.wp.le h₁).trans F.wt.le)
  have hb := h1.sub h.wl F.wt.le
  have hd₁ := l1.sub (h.Jhi.mul hf.2) ((mul_le_of_le_one_right F.jp.le h₁).trans F.jt.le)
  have hd₂ := l1.sub h.Jhi F.jt.le
  have hj := hd₂.mul (l1.add (h.al.mul h.kl))
  have hi := cubic_test hj hf.2 h1 ha hb hd₁ hd₂ (l1.add (h.kl.mul hf.1))
    (l1.add h.kl) hx hy hs hc
  have eq (v : ℝ) : (1-v*t)*X+(1-v)*Y = 1-v*μ := by
    linarith only [hs,congrArg (fun z => v*z) hv]
  have eq' : (1+F.k*t)*X+(1+F.k)*Y = 1+F.k*μ := by
    linarith only [hs,congrArg (fun z => F.k*z) hv]
  change t*X+1*Y = μ at hv
  change 4*(t*X+1*Y)*( (1-F.w*t)*X+(1-F.w)*Y )^2 ≤
    (1-F.J)*(1+F.a*F.k)*((1-F.J*t)*X+(1-F.J)*Y)*((1+F.k*t)*X+(1+F.k)*Y) at hi
  rw [hv,eq,eq,eq'] at hi
  apply hu.not_ge
  unfold Scale.minimum
  exact hi.trans_eq (by ac_rfl)

end Inside

end Test

end
end SPR.N8.Horizontal
