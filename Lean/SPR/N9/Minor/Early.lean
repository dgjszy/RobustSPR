import SPR.N9.Minor.Order
import SPR.N9.Minor.Chord

/-!
# One chord, with the last two gains read against the second 4
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem first :
    Ratio.step L.b L.u 0 - Ratio.step L.b L.u L.r + Ratio.step L.b L.u L.v + Ratio.step L.b L.u L.f+
        Ratio.step L.b L.u L.w + Ratio.step L.b L.u L.w <
      Ratio.step L.b L.u L.s + Ratio.step L.b L.u L.h + Ratio.step L.b L.u L.l := by
  have he := L.a₁.balance L.a₂ L.ok true true (by decide) (by decide)
  rw [L.a₁.weak_growth L.a₂ L.ok false,L.a₁.weak_growth L.a₂ L.ok true,
    L.a₁.edge_growth L.a₂ L.ok false true (by decide),
    L.a₁.edge_growth L.a₂ L.ok true true (by decide)] at he
  have h₁ := step_left L.bu L.ρc L.cb
  have h₂ := step_middle L.bξ L.ξπ L.πu
  have h₃ := step_right L.bu L.uγ L.γj
  have h₄ := step_right L.bu (L.uγ.trans L.γδ) L.δz
  have h₅ := step_right L.bu L.uv L.vA
  have h₆ := step_right L.bu L.uf L.fd
  have h₇ := step_right L.bu L.uw L.wN₁
  have h₈ := step_right L.bu L.uw L.wo₁
  linarith! only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

def slope := 1 / (L.b - L.r) - 1 / (L.s - L.b) - 1 / (L.h - L.b) - 1 / (L.l - L.b)

theorem amount : 1 / L.b - 1 / (L.v - L.b) - 1 / (L.f - L.b) - 2 / (L.w - L.b) < L.slope := by
  have h₁ := sub_neg.mpr (step_left L.bu L.rp L.rb)
  have h₂ := step_neg L.bu L.uv
  have h₃ := step_neg L.bu L.uf
  have hx := min3 (Real.exp_pos _) (Real.exp_le_one_iff.mpr h₁.le)
    (Real.exp_le_one_iff.mpr h₂.le) (Real.exp_le_one_iff.mpr h₃.le)
  have hp := Real.exp_lt_exp.mpr L.first
  have ha := step_right L.bu L.uw L.wh
  have hb := step_right L.bu L.uw (L.wh.trans L.hl)
  have hw := step_right L.bu L.uf L.fw
  have hm : Ratio.step L.b L.u 0 - Ratio.step L.b L.u L.r +
      Ratio.step L.b L.u L.v + Ratio.step L.b L.u L.f
      < Ratio.step L.b L.u L.w := by linarith only [h₁,h₂,hw]
  simp only [Real.exp_add] at hp
  have hs := Real.exp_lt_exp.mpr hm
  rw [Real.exp_add,Real.exp_add] at hs
  have ht := shift_price (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))
    hs.le (Real.exp_lt_exp.mpr ha).le (Real.exp_lt_exp.mpr hb).le hp
  have hn := lt_of_le_of_lt (add_le_add hx (le_refl _)) ht
  rw [exp_right L.bu L.uv,exp_right L.bu L.uf,exp_right L.bu L.uw,exp_right L.bu L.us,
    exp_right L.bu (L.uw.trans L.wh),exp_right L.bu (L.uw.trans (L.wh.trans L.hl))] at hn
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr L.bu).le
  unfold slope
  rw [show 2 / (L.w - L.b) = 2 * (1 / (L.w - L.b)) by ring]
  linarith only [hn,exp_left L.rp L.rb L.bu]

end Frame

end
end SPR.N9.Minor

