import SPR.N8.Limits445.Small

/-!
# Excluding the first interval without any lower bound on i
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B)

theorem reject (P : Profile) (ht : P.Touch) (hi : P.G.i ≤ 1 / 1000)
    (hr : P.r < 2) (hu : -5 ≤ P.U) (he : P.G.b * P.Q.e ≤ 4) : False := by
  have hz : P.G.z ≤ 1 / 100 := by linarith only [P.G.zb, P.G.bi, hi]
  have ha : 9 / 10 ≤ P.G.a := by unfold Geometry.a; linarith only [hz]
  have h₁ := lowprice P hi hr
  have h₂ := lowfee P ha
  have h₃ := firstprice P hu hz
  have h₄ := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])
  have hh := (mul_le_mul h₄ h₃ (by norm_num) (by linarith only [h₄])).trans_lt (P.price_a ht)
  have hv : P.G.u < 1 := mix_lt P.G.b1 (P.G.tj.trans P.G.J1)
  have hx := (mul_lt_of_lt_one_left P.G.up P.G.a1).trans hv
  linarith only [hh, mul_le_of_le_one_left P.roof_pos.le hx.le, lowroof P hi he]

include H A L

theorem threshold : 1 / 1000 < B.G.i := by
  by_contra! hi
  have h : 1 / 2 ≤ B.G.a := by unfold Geometry.a; linarith only [hi, B.G.zb, B.G.bi]
  exact reject B.profile B.touch hi (distance H) (signed H L) (small_pitch H A h)

end
end SPR.N8.Limits445
