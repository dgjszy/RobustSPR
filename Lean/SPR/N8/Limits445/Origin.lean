import SPR.N8.Hermite445.Actual
import SPR.N8.Terminal445.Uniform

/-!
# Uniform upper bounds from the first comparison
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B)

theorem mix_lt {x y : ℝ} (hx : x < 1) (hy : y < 1) : x+(1-x)*y < 1 := by
  linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

theorem shrink_lt (C : Reading) : C.shrink C.G.i < 1 :=
  (mul_lt_of_lt_one_right
    (add_pos C.G.ip (mul_pos (sub_pos.mpr C.G.i1) C.G.tpos))
    (mix_lt C.G.i1 C.G.J1)).trans (mix_lt C.G.i1 (C.G.tj.trans C.G.J1))

include H

theorem small_ρ : B.ρ < 1-B.G.i := by
  have hh := mul_lt_of_lt_one_right (add_pos B.ρpos (sub_pos.mpr B.G.i1)) (shrink_lt B)
  linarith only [hh, Reading.cut_i H]

theorem multiplier : B.profile.lam₀ ≤ 1000001/1000000 := by
  have hu := (near H).trans_lt (small_ρ H)
  norm_num [ε, Window445.count] at hu
  change B.profile.r/(1-B.G.i) ≤ _
  rw [div_le_iff₀ (sub_pos.mpr B.G.i1)]
  linarith only [hu,B.G.i1]

theorem distance : B.profile.r < 2 := by
  have h := multiplier H
  change B.profile.r/(1-B.G.i) ≤ _ at h
  rw [div_le_iff₀ (sub_pos.mpr B.G.i1)] at h
  linarith only [h,B.G.ip]

theorem delta : 1 ≤ 2*B.G.Δ := by
  linarith only [mul_pos B.G.Δp (sub_pos.mpr (small_ρ H)), B.delta, mul_pos B.G.Δp B.G.ip]

end
end SPR.N8.Limits445
