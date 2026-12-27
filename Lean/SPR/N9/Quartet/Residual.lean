import SPR.N9.Quartet.Quintic

/-!
# The positive residual term has a strictly larger slope
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)

include F in
theorem j_rate :
    ∃ a, Rate L.p K.J a ∧
      L.degreeMean / L.p + (1 / (L.l - L.p) + I.slope L.p) / 2 < a := by
  obtain ⟨hp,b,hb,hb₀⟩ := I.inside.up
  have hh : Rate L.p I.inner (b / I.inner L.p) := by
    unfold Rate
    rw [mul_div_cancel₀ _ hp.ne']
    exact hb
  have he := divide hh (((Quartet.third (unit L.pp)).mul (down L.pl)).mul (down I.pW).square)
    (mul_pos (mul_pos (pow_pos L.pp 3) (sub_pos.mpr L.pl)) (sq_pos_of_pos (sub_pos.mpr I.pW)))
  refine ⟨_,he.mul ((L.price L.pp).mul F.c_rate),?_⟩
  have h₀ := div_nonneg hb₀ hp.le
  have h₁ := F.c_low
  have h₂ := div_pos I.gp (mul_pos L.pp (add_pos L.pp I.gp))
  change L.degreeMean / L.p + _ < _ + (mean L.W L.p / L.p + F.rel)
  have h₃ := div_le_div_of_nonneg_right (Laurent.monotone L.odd L.mpos L.mp) L.pp.le
  unfold Plot.slope Plot.debt Frame.degreeMean
  linarith only [h₀,h₁,h₂,h₃,one_div_pos.mpr (sub_pos.mpr I.pW),
    show 3 / L.p = 3 * (1 / L.p) by ring]

end Shape

end
end SPR.N9.Quartet
