import SPR.N8.Reverse567.Poles

/-!
# Gain at an arbitrary point beyond i

The first lower bound of (226) is strict, since the quadratic remainder
has both roots below the pivot. No assumption about equality at s is used.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def liftE (B : Frame) (w t : ℝ) :=
  B.W w * B.U t * (t - B.ρ) * (t - B.π) / (B.G * t)

def gapE (B : Frame) := B.α+B.i-B.ρ-B.π

variable {w t : ℝ} (P : B.Pivot w)

include H P

theorem Data.gainProduct (ht : B.i < t) :
    B.G * w < B.W w * B.U t * (w - B.α) := by
  have he := mul_lt_mul_of_pos_right (H.gain P (B.ui.trans ht)) P.pw
  have hh := congrArg (fun z => z*B.U t) (priceEq P)
  dsimp only at hh
  linarith only [he,hh]

theorem Data.lift (ht : B.i < t) : t - w < B.liftE w t := by
  have hw := P.wi.trans ht
  have hr := sub_pos.mpr (B.ρπ.trans P.pπ)
  have hp := sub_pos.mpr P.pπ
  have hq := sub_pos.mpr ht
  have hα := B.αp
  have ht' := B.ip.trans ht
  have hm : B.ρ*B.π < B.α*t := H.prefix.trans (mul_lt_mul_of_pos_left ht B.αp)
  have hc : t*(t-w)*(w-B.α) < w*((t-B.ρ)*(t-B.π)) := by
    linarith only [mul_pos ht' (mul_pos hr hp),mul_lt_mul_of_pos_left hm (sub_pos.mpr hw)]
  rw [liftE,lt_div_iff₀ (mul_pos B.Gp ht')]
  apply lt_of_mul_lt_mul_left _ P.pw.le
  linarith only [mul_lt_mul_of_pos_left hc (mul_pos P.ws (Upos (B.si.trans ht))),
    mul_lt_mul_of_pos_right (H.gainProduct P ht) (mul_pos ht' (sub_pos.mpr hw))]

theorem Data.lift' (ht : B.i < t) :
    (t - B.i + B.gapE) * (t - B.α) * w / (t * (w - B.α)) < B.liftE w t := by
  have ht' := B.ip.trans ht
  have hp := P.pw
  have hg := B.Gp
  have ha := sub_pos.mpr P.pα
  have he := mul_pos (sub_pos.mpr B.αρ) (sub_pos.mpr (B.αρ.trans B.ρπ))
  have hr := sub_pos.mpr (B.ρi.trans ht)
  have hπ := sub_pos.mpr (B.πi.trans ht)
  unfold liftE gapE
  field_simp
  linarith only [mul_lt_mul_of_pos_right (H.gainProduct P ht) (mul_pos hr hπ),
    mul_pos (mul_pos hg hp) he]

end Frame

end
end SPR.N8.Reverse567
