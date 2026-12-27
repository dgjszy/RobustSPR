import SPR.N8.TailPeak.Model
import SPR.N8.TailPeak.Cover
import SPR.N8.TailPeak.Weighted

/-!
# Interpreting the low region in terms of the displaced point
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

def compared (k : Mode) (i : ℕ) (b : ℝ) :=
  let z := probe P.A P.e
  6 * U k P.A * (z + P.ℓ) * (z - 1) * z ^ 4-
    25 * P.e * rate k P.A z * (z - b) * P.cap (4 - (i : ℝ)) b (b - 1) * (z - 1) ^ (2 - i) * z ^ i

set_option maxHeartbeats 1200000 in
-- Match the integer scales before expanding the three fixed powers.
theorem readLow (k : Mode) (i : Fin 3) {y o w b : ℝ}
    (hy : eMax k (120 * P.A) * y = 240 * P.e) (ho : 240 + (240 * P.A - 240) * o = 240 * b)
    (hw : cut k (120 * P.A) * w = 240 * P.ℓ) (h : 0 ≤ low k i (120 * P.A) y o w) :
    0 ≤ P.compared k i b := by
  have he : P.p₀ = P.A+P.e := by unfold e; ring
  have hd := den k P.Ap
  have hz : 3*(240*P.A)+5*(240*P.e) = 720*probe P.A P.e := by unfold probe; ring
  simp only [low,scale,N,Nat.cast_ofNat,show (2:ℝ)*(120*P.A) = 240*P.A by ring,hy,ho,hw,hz,
    reU k P.Ap, factor k P.Ap] at h
  apply nonneg_of_mul_nonneg_right _ (show 0 < (240*denom k (240*P.A))^2*720^6/3 by positivity)
  unfold compared cap
  rw [he]
  fin_cases i <;> norm_num at h ⊢ <;> linarith only [h]

end Point

end
end SPR.N8.TailPeak
