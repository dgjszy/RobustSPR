import SPR.N8.Bounds445.Start
import SPR.N8.Bounds445.Pivot

/-!
# A downward-rounded estimate for the fourth power in the window
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

variable {S : Window445.Sample P} {p : ℕ} (hp : val p = S.β)

theorem fourthLo {a : ℕ} {x : ℝ} (h : Lo a x) : Lo (sqL (sqL a)) (x ^ 4) :=
  h.square.square.to (by exact le_of_eq (by ring))

theorem compare_gain {c y : ℝ} (S : Window445.Sample P) (hy : P.G.J ≤ y)
    (hc : c < 1) (hh : (1 - c) ^ 4 * (y - S.R) ≤ (1 - S.R) ^ 4 * (y - c)) :
    (1 - c) ^ 4 ≤ S.gap ^ 4 / S.v * (1 - c / y) := by
  have hu := P.G.Jpos.trans_le hy
  have he : S.v ≤ 1 - S.R / y := by
    rw [S.v_eq]
    exact sub_le_sub_left (div_le_div_of_nonneg_left S.Rp.le P.G.Jpos hy) _
  rw [div_mul_eq_mul_div, le_div_iff₀ S.vp]
  apply le_trans (mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr hc.le) 4))
  unfold Window445.Sample.gap
  field_simp
  linarith only [hh]

include h hp

/-- If the proposed minimizer reaches one, the integer numerator is zero.
Otherwise its upper neighbor controls the power and its lower neighbor
controls the denominator. -/
theorem gain : Lo (b.gain p) (S.gap ^ 4 / S.v) := by
  let c := pivot (val p * val b.t) (val p * val b.T) (val b.J)
  have ha : Approx (b.minimizer p) c := Approx.clamp b p
  have hl : val p * val b.t ≤ S.R := by
    rw [hp]
    exact mul_le_mul_of_nonneg_left h.t.le S.bp.le
  have hu : S.R ≤ val p * val b.T := by
    rw [hp]
    exact mul_le_mul_of_nonneg_left h.T.le S.bp.le
  have hy := S.RJ.trans_le h.J.le
  have hc : 0 ≤ c := (nn _).trans ha.le
  have hg := div_nonneg (pow_nonneg S.gp.le 4) S.vp.le
  rcases lt_or_ge c 1 with hv|hv
  · have he := pivot_lt hl hy hv
    have hi := h.J.le
    have hz := P.G.Jpos.trans_le hi
    have h₁ := fourthLo ((show Hi (b.minimizer p + 1) c from ⟨hc, ha.ge⟩).comp hv.le)
    have h₂ := ((show Lo (b.minimizer p) c from ha.le).div (Hi.self b.J)
      hz).comp ((div_le_one hz).mpr he.le)
    exact lower h₁ h₂ hg (compare_gain S hi hv (pivot_bound hl hu hy hv))
  · have hh : unit ≤ b.minimizer p + 1 := vle.mp (vone.trans_le (hv.trans ha.ge))
    unfold Cell.gain
    dsimp only
    rw [Nat.sub_eq_zero_of_le hh]
    simp only [sqL, down, quot, zero_mul, Nat.zero_div]
    exact Lo.zero hg

end Fits

end
end SPR.N8.Bounds445
