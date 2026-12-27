import SPR.N9.SecantCap.Fifth

/-!
# Uniform lower bound on the sum of the two low shares

This applies to any face of the regular word. The right-hand side
uses the physical normalization root. The first contact may be at zero.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

/-- The low shares cannot simultaneously approach zero. -/
theorem forced : z M < 50 * (R M + z M * EarlyCharge.U M) := by
  by_contra! hs
  exact exclude (np M) (fp M) (tp M) (tu M) (qp M) (qu M).le
    (lower M hs) (upper M hs) (tiny M hs) (shift M hs)
    (split M) (EarlyCharge.price_nonneg M) (charge M hs) (one M) (product M)

/-- The invariant form after normalizing the second lower even root. -/
theorem normalized : 1 / 50 < R M / z M + EarlyCharge.U M := by
  have hz := RiseData.zp M
  field_simp
  linarith only [forced M]

end SPR.N9.SecantCap
end
