import SPR.N9.Quartet.Tangent

/-!
# A common divisor for the two comparison spectra
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)


open SPR.N8.Five (frac)

def reduced (t : ℝ) := I.inner t / (t ^ 3 * (L.l - t) * (I.W - t) ^ 2)

theorem split {t : ℝ} (hv : L.v < t) (hl : t < L.l) : I.G t = I.reduced t * I.Y t := by
  have ht := L.vpos.trans hv
  have hw := sub_pos.mpr (hl.trans (L.lw.trans I.wW))
  have hs := sub_pos.mpr hl
  unfold G gamma factor reduced Y Frame.core frac
  rw [sub_zero]
  field_simp

theorem reduce {t : ℝ} (hv : L.v < t) (hl : t < L.l) :
    L.density t * I.reduced t * I.a t ^ 2 = L.U t ^ 2 := by
  have ht := L.vpos.trans hv
  have hw := sub_pos.mpr (hl.trans (L.lw.trans I.wW))
  have hs := sub_pos.mpr hl
  have hb := sub_pos.mpr (I.βv.trans hv)
  have hr := sub_pos.mpr (L.rv.trans hv)
  have hu := sub_pos.mpr (L.sv.trans hv)
  unfold Frame.density reduced inner frac a Frame.U
  field_simp

theorem left_product (t : ℝ) (hv : L.v < t) (hl : t < L.l) :
    L.density t * (I.G t * I.Zed t ^ 2) = L.S.eval t := by
  rw [I.split hv hl,I.real]
  have h₀ : (L.density t * I.reduced t * I.a t ^ 2) / L.U t ^ 2 = 1 := by
    rw [I.reduce hv hl,div_self (sq_pos_of_pos (L.late hv)).ne']
  unfold Zed A Y
  rw [div_pow]
  linear_combination (L.V t ^ 2 * L.core I.g t) * h₀

end Plot

end
end SPR.N9.Quartet

