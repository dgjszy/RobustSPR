import SPR.N8.TailPeak.Coordinates

/-!
# Lower bounds for the slope and curvature of the main term
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def minimum (A α β : ℝ) := 2*(A-1)*(A-3)+8*(A-1)*α+2*β

theorem lowerSlope : 2 * (P.A - 1 + P.α) < P.slope := by
  unfold slope first
  linarith only [P.Jp,P.IB,P.HI,P.CH]

theorem lowerCurve {f b : ℝ} (hf : f ≤ P.α) (hb : b ≤ P.β)
    (hz : 1 ≤ 2 * f) : minimum P.A f b < P.curve := by
  let z := 2*P.B-P.I-P.C
  have hp : 0 < z := by unfold z; linarith only [P.IB,P.HI,P.CH]
  have hm : 0 < 4*P.A-4-2*P.B+4*P.α := by linarith only [P.BA,P.Ap,hf,hz]
  have hh : 0 < 4*(2*(P.A-1+P.α)+z)-4+2*(P.J-1) := by
    linarith only [P.Ap,P.Jp,hf,hz,hp]
  have he := mul_pos hh (sub_pos.mpr P.Jp)
  have ht := mul_pos hm hp
  unfold z at he ht
  unfold minimum curve slope first second
  linarith only [he,ht,sq_nonneg (P.B-P.I),sq_nonneg (P.B-P.C),
    sq_nonneg (2*P.B-P.I-P.C),mul_le_mul_of_nonneg_left hf (sub_pos.mpr P.Ap).le,hb]

end Point

end
end SPR.N8.TailPeak
