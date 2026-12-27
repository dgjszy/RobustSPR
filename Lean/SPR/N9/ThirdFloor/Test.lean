import SPR.N9.ThirdFloor.Oppose

/-!
# Scalar obstruction, ready for the actual physical readings

No entry prescribes a relative order between the high weak root and
the third lower even root. The fixed cut is tested at the same μ.
-/

noncomputable section
namespace SPR.N9.ThirdFloor

/-- Scalars in units of the second true lower even root. -/
structure Data where
  μ : ℝ
  R : ℝ
  q : ℝ
  d : ℝ
  N : ℝ
  E : ℝ
  T : ℝ
  η : ℝ
  U : ℝ
  gain : 0 < μ
  gap : 0 < d
  root : 0 < R
  near : 0 < q - R
  even : (1 - q) * R < (q - R) * N
  far : q - R < N
  odd : 0 < η
  low : 0 < E
  offset : 1 - d - E < η
  step : 0 < T
  top : T < 1
  first : μ * η * U * (1 - R) < R * (1 + d - R)
  fixed : q * (1 - R - μ) < μ * (1 - q - R) * (1 - U)
  third : 17 * μ * E^2 * (1 - U) < 12 * (E + d) * q * T
  fifth : 17 * (1 - q) * E < (17 * μ * (1 - q) + 12) * (1 - T)
  loss : (1 - μ) * (1 + d)^2 < 1
  remote : (1 - μ) * (1 + d) * (1 + N) < 1 - q
  slope : (1 - R) * (d + q) < μ * (E + 2 * d)

namespace Data

variable (A : Data)

theorem location (hm : A.μ ≤ 1 / 3) (hb : A.q < 1 / 4) :
    17 * A.E^2 < 18 * (A.E + A.d) * A.T := by
  have hq : 0 < A.q := by linarith only [A.root,A.near]
  have hh : 2 / 3 * A.q < A.μ * (1 - A.U) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 - A.q - A.R by
      linarith only [A.near,hb])
    linarith only [A.fixed,mul_le_mul_of_nonneg_left hm hq.le,
      mul_nonneg hq.le A.near.le,sq_nonneg A.q]
  apply lt_of_mul_lt_mul_right _ hq.le
  linarith only [A.third,mul_lt_mul_of_pos_right hh (sq_pos_of_pos A.low)]

theorem space (hm : A.μ ≤ 1 / 3) (hb : A.q < 1 / 4) :
    A.E < 4 / 3 * (1 - A.T) := by
  have ht := sub_pos.mpr A.top
  have hp : 0 < 1 - A.q := by linarith only [hb]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [A.fifth,mul_le_mul_of_nonneg_right hm (mul_pos hp ht).le,
    mul_lt_mul_of_pos_right hb ht,ht]

/-- Small gain fails already in the scalar relaxation. -/
theorem above : 1 / 3 < A.μ := by
  by_contra! hm
  have hq : 0 < A.q := by linarith only [A.root,A.near]
  obtain ⟨_,hq',hr,hc⟩ :=
    radius hm A.root hq A.gap A.near A.even A.far A.remote
  have hd := (small_gap A.gap hm A.loss).le
  have hm' := product A.gain hm A.gap A.low hq hr A.slope
  exact oppose A.gap hd A.low A.odd A.offset (A.space hm hq') (A.location hm hq')
    (share A.gain A.low A.step hm' A.third) (early A.gain A.gap hd A.root hr hc A.first)

end Data
end SPR.N9.ThirdFloor
end
