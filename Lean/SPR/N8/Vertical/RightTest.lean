import SPR.N8.Vertical.Blend
import SPR.N8.Vertical.Upper
import SPR.N8.Horizontal.LeftTest

/-!
# Covering the optimized right frequency without discretizing it
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

open Horizontal.Test

namespace Test

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

theorem right_ok : right b = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [right,Bool.and_eq_true,decide_eq_true_eq,positive] at he
  obtain ⟨⟨⟨hd,hv⟩,hs'⟩,hc⟩ := he
  let q : Fr := 1/(2-(b 3).lo)
  let t := val q
  obtain ⟨μ,hp,ht,hl,hu⟩ := F.moving
  let S := val (sh b)
  have H := exact_val (sh b) hv
  have Hs : F.s ≤ S := above h.shi hv
  have Ht : S ≤ 1 := H.2.check l1 hs'
  have hf := exact_val q hd
  have ht₁ : 0 ≤ t := hf.1.nn
  have ht₂ : t ≤ μ := le_trans
    (below (l1.div (h2.sub h.wl (by linarith only [F.wt]))
      (sub_pos.mpr (by linarith only [F.wt]))) hd) hl
  have h₁ := ht₂.trans ht.le
  obtain ⟨X,Y,hx,hy,hs,hv⟩ := Horizontal.Test.line ht₂ ht.le
  have ha := h1.sub (h.wl.mul hf.1) ((mul_le_of_le_one_right F.wp.le h₁).trans F.wt.le)
  have hb := h1.sub h.wl F.wt.le
  have hs₀ := mul_le_one₀ Ht ht₁ h₁
  have hd₁ := l1.sub (H.2.mul hf.2) hs₀
  have hd₂ := l1.sub H.2 Ht
  have hm := h1.sub (h.tl.mul (H.1.mul hf.1))
    (mul_le_one₀ F.tt.le (mul_nonneg H.1.nn ht₁) hs₀)
  have hn := h1.sub (h.tl.mul H.1) (mul_le_one₀ F.tt.le H.1.nn Ht)
  have hi := four (l1.add (h.al.mul h.kl)) hf.2 ha hb hd₁ hd₂
    (l1.add (h.kl.mul hf.1)) (l1.add h.kl) hm hn hx hy hc
  have eq (v : ℝ) : (1-v*t)*X+(1-v)*Y = 1-v*μ := by
    linarith only [hs,congrArg (fun z => v*z) hv]
  have eq' : (1+F.k*t)*X+(1+F.k)*Y = 1+F.k*μ := by
    linarith only [hs,congrArg (fun z => F.k*z) hv]
  have hm' : (1-F.τ*(S*t))*X+(1-F.τ*S)*Y = 1-F.τ*(S*μ) := by
    linarith only [hs,congrArg (fun z => F.τ*S*z) hv]
  rw [one_mul] at hv
  change 4*(t*X+Y)*((1-F.w*t)*X+(1-F.w)*Y)^2*((1-F.τ*(S*t))*X+(1-F.τ*S)*Y) ≤
    (1+F.a*F.k)*((1-S*t)*X+(1-S)*Y)^3*((1+F.k*t)*X+(1+F.k)*Y) at hi
  rw [hv,eq,eq,eq',hm'] at hi
  exact (F.upper_test Hs Ht hp ht hu).not_ge hi

end Inside

end Test

end
end SPR.N8.Vertical

