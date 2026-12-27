import SPR.N9.Quartet.RealWidth

/-!
# The rising width at the first contact determines the deficit
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


def delta := L.W.eval L.m / (L.U L.m * I.b L.p)

def price := (1 + 2 * I.q) * I.e - I.q - L.K * I.delta / L.m

theorem dp : 0 < I.delta := div_pos (L.positive L.mpos) (mul_pos (L.late L.vm) I.bp)

theorem actual {t : ℝ} (hv : L.v < t) :
    I.Zed t = I.b t + L.W.eval t / L.U t := by
  rw [I.difference,Zed,B,sub_div,mul_div_cancel_right₀ _ (L.late hv).ne']
  ring

theorem companion : I.b L.m / I.b L.p = (1 - I.e) * (1 + I.q) := by
  have he : L.m - I.Ω = L.p - I.Ω - 1 := by linarith only [L.step]
  have hf : I.Z - L.m = I.Z - L.p + 1 := by linarith only [L.step]
  have hz : 0 < 1 + L.W.coeff 4 := ζp
  have hm := sub_pos.mpr I.Ωp
  have hp := sub_pos.mpr I.pZ
  rw [b,b,he,hf,e,q]
  field_simp

theorem delta_eq : I.delta = I.r + (I.e - 1) * (1 + I.q) := by
  rw [r,I.actual L.vm,add_div,I.companion,div_div]
  unfold delta
  ring

end Plot

end
end SPR.N9.Quartet

