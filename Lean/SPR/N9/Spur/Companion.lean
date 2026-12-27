import SPR.N9.Spur.Nodes

/-!
# The additional root is in the admissible interval between the two origins
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Project

variable {B : Data} {I : Interp B} (P : Project I)

theorem negative : 0 < P.N (-I.ρ) := by
  obtain ⟨R⟩ := P.coords
  have he := neg_neg_of_pos I.rp
  have hg := B.τp.trans R.tg
  have hk := B.vpos.trans R.vk
  have hn := B.vpos.trans R.vn
  have h : 0 < P.W (-I.ρ) := by
    rw [R.eq]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (he.trans R.pf)) (sub_neg.mpr (he.trans hg)))
        (sub_neg.mpr (he.trans hk))) (sub_neg.mpr (he.trans hn))
  simpa [N] using mul_pos (mul_pos_of_neg_of_neg he (sub_neg.mpr (he.trans I.bp))) h

theorem origin : P.N 0 < 0 := by
  simpa [N] using mul_neg_of_pos_of_neg I.zp
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg I.rp (neg_neg_of_pos I.po)) B.tR)

theorem atTau : 0 < P.N B.τ := by
  simpa [N,Layout.R] using mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg B.τp (sub_neg.mpr I.tb)) P.tau

theorem atBeta : P.N I.β < 0 := by
  simpa [N] using mul_neg_of_pos_of_neg I.zp (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (add_pos I.bp I.rp) (sub_neg.mpr I.bo))
    (B.Rpos (B.open_early I.ab I.bu)))

theorem atOmega : 0 < P.N I.Ω := by
  simpa [N] using mul_pos (mul_pos I.po (sub_pos.mpr I.bo)) P.omega

include P

theorem companion :
    ∃ C, ∃ σ : ℝ, 0 < σ ∧ σ < I.ρ ∧
      Nonempty (Form.Rising C (1 + I.ζ) 0 B.τ I.β I.Ω) ∧
      ∀ t, (t * (t - I.β)) ^ 2 * B.Q₀ t =
        (I.ζ * ((t + I.ρ) * (t - I.Ω))) ^ 2 * B.R B.L t + B.D.eval t / I.ω * ((t + σ) * C t) := by
  obtain ⟨D,hd,he,hg⟩ := P.cut
  have hn := neg_neg_of_pos I.rp
  have h₁ := pos_of_mul_pos_right (show 0 < B.U (-I.ρ) * D (-I.ρ) by
    rw [← he]; exact P.negative) (B.Uearly (hn.trans B.upos)).le
  have h₂ := neg_of_mul_neg_right ((he 0) ▸ P.origin : B.U 0 * D 0 < 0) (B.Uearly B.upos).le
  obtain ⟨s,hs,hs₀,h₀⟩ := hd.down hn h₁ h₂
  obtain ⟨C,hc,hc'⟩ := hd.cut h₀
  have hf (t : ℝ) : P.N t = B.U t * ((t - s) * C t) := by rw [he,hc']
  refine ⟨C,-s,neg_pos.mpr hs₀,by linarith only [hs],
    hc.rise B.τp I.tb I.bo ?_ ?_ ?_ ?_,?_⟩
  · rw [hc'] at h₂
    exact neg_of_mul_neg_right h₂ (sub_pos.mpr hs₀).le
  · exact pos_of_mul_pos_right (pos_of_mul_pos_right
      ((hf B.τ) ▸ P.atTau : 0 < B.U B.τ * ((B.τ - s) * C B.τ)) (B.Uearly B.τu).le)
      (sub_pos.mpr (hs₀.trans B.τp)).le
  · exact neg_of_mul_neg_right (neg_of_mul_neg_right
      ((hf I.β) ▸ P.atBeta : B.U I.β * ((I.β - s) * C I.β) < 0) (B.Uearly I.bu).le)
      (sub_pos.mpr (hs₀.trans I.bp)).le
  · exact pos_of_mul_pos_right (pos_of_mul_pos_right
      ((hf I.Ω) ▸ P.atOmega : 0 < B.U I.Ω * ((I.Ω - s) * C I.Ω)) (B.Ulate I.vo).le)
      (sub_pos.mpr (hs₀.trans I.po)).le
  · intro t
    have hh := he t
    unfold N at hh
    rw [← sub_eq_add_neg,← hc',I.gap,mul_div_cancel_left₀ _ I.wp.ne']
    linear_combination (t * (t - I.β)) * hg t - I.ζ * ((t + I.ρ) * (t - I.Ω)) * hh

end Project

end
end SPR.N9.Spur

