import SPR.N9.Short66.Affine
import SPR.N9.Short66.Floor
import SPR.N9.Short66.Box

/-!
# The two short ranges use the same physical projection
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

theorem reject (s : Zone) (he : earlyReading G) (hv : G.V*8 ≤ 9)
    (ht : threshold s ≤ G.H) (hl : G.ℓ*9 ≤ width s) (D : Source G) : False := by
  have hc := limit_ok D s ht he
  have hb := raise_gain D (clip_Y s)
  have hh := cost_lower D.toCoeffs s (clip_pos s) (clip_Y s) hl (clip_level s)
  have h := hh.trans_lt ((upper D (by linarith only [ht,(level s).2.2])).trans_le
    (cost_mono D hb hc))
  have hp := (below_c D).trans_le (mul_le_mul_of_nonneg_left hc G.vp.le)
  have hf (t : Bool) := endpoint s t G.lp G.l1.le hl (clip_pos s)
    (clip_lower D s ht) (clip_level s) (np D) (budget_lt D).le charge_nn (cn D).le
    G.vp.le hv ((cp D).le.trans hc)
  exact h.not_ge (interpolate G.sp hp (hf false) (hf true))

include S in
theorem regions (he : earlyReading G) (hv : G.V*8 ≤ 9) (ht : 5 ≤ 7*G.H) :
    8 < 9*G.ℓ ∧ 6*G.H < 5 := by
  constructor
  · by_contra! hl
    exact reject .seven he hv (by norm_num [threshold,rank]; linarith only [ht])
      (by norm_num [width]; linarith only [hl]) S
  · by_contra! hh
    exact reject .six he hv (by norm_num [threshold,rank]; linarith only [hh])
      (by norm_num [width]; linarith only [G.l1]) S

end
end SPR.N9.Short66
