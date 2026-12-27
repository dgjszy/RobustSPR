import SPR.N8.TailPeak.Ceiling
import SPR.N8.TailPeak.Model
import SPR.N8.TailPeak.Cover

/-!
# The compact upper coordinate and the chord inequality
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

theorem readHigh (k : Mode) {y w : ℝ}
    (hy : eMax k (120 * P.A) * y = 240 * P.e)
    (hw : cut k (120 * P.A) * (1 - w) + 240 * w = 240 * P.ℓ * (1 - w))
    (hw' : w < 1) (h : 0 ≤ high k (120 * P.A) y w) :
    0 ≤ P.roof (U k P.A) (g k P.A) := by
  have he : P.p₀ = P.A+P.e := by unfold e; ring
  have hd := den k P.Ap
  have hp := sub_pos.mpr hw'
  simp only [high,scale,N,Nat.cast_ofNat,Nat.cast_one,show (2:ℝ)*(120*P.A) = 240*P.A by ring,
    hy,hw,reU k P.Ap,reG k P.Ap] at h
  apply nonneg_of_mul_nonneg_right _
    (show 0 < 240^4*denom k (240*P.A)^2*(1-w)^2 by positivity)
  unfold roof V
  rw [he]
  linarith only [h]

end Point

end
end SPR.N8.TailPeak
