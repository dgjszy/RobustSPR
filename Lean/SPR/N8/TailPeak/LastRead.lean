import SPR.N8.TailPeak.LastPolys
import SPR.N8.TailPeak.Sharp

/-!
# Restoring the actual reciprocal distances
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test Conditions

set_option maxHeartbeats 900000 in
-- All distances use the same extra factor, bot k x.
theorem lastRead {k : Mode} {y o : ℝ} (hd : 0 < bot k (120 * P.A))
    (hy : 240 * top k (120 * P.A) * (1 - y) + baseG k * bot k (120 * P.A) * y =
      240 * P.G * bot k (120 * P.A))
    (ho : baseE k (120 * P.A) * bot k (120 * P.A) +
      (240 * P.G * bot k (120 * P.A) - 240 * P.A * bot k (120 * P.A) -
        baseE k (120 * P.A) * bot k (120 * P.A)) * o = 240 * P.e * bot k (120 * P.A))
    (h : 0 ≤ Test.cost k (120 * P.A) y o) : 0 ≤ finalCost P k := by
  have hd' := den k P.Ap
  have he : P.p₀ = P.A+P.e := by unfold e; ring
  simp only [Test.cost,N,scale,Nat.cast_ofNat,Nat.cast_one,
    show (2:ℝ)*(120*P.A) = 240*P.A by ring,hy,ho,reU k P.Ap,reG k P.Ap] at h
  apply nonneg_of_mul_nonneg_right _
    (show 0 < (240*bot k (120*P.A))^4*denom k (240*P.A)^2 by positivity)
  unfold finalCost
  rw [he]
  linarith only [h]

end Point

end
end SPR.N8.TailPeak
