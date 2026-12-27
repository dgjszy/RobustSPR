import SPR.N9.LowWindow.Map

/-!
# The gain laws after changing the unit of length

The two fixed-side estimates with a variable lower credit use
exactly the same inverse gain as the two prices at h and k.
-/

noncomputable section
namespace SPR.N9.LowWindow

def Chart.Z (v : Chart) := (1 - v.P) / (1 - v.c)
def Chart.read (v : Chart) (u : ℝ) := (1 - v.R) * ((1 + v.P) * u / (1 + v.P * u))

structure Gain (v : Chart) : Prop where
  square : (1 - v.μ) * v.h ^ 2 < PeakReserve.cost (v.s * v.P) v.C
  two : (1 - v.μ) * v.h * v.k < v.s * v.P
  left : (v.h - v.R) * (v.h - v.P) < v.μ * v.h * (v.h - v.η)
  right : (v.k - v.R) * (v.k - v.P) < v.μ * v.k * (v.k - v.η)
  tilt : (1 - v.r) * v.Z + (1 - v.e) * v.G * (1 - v.Z) < v.μ
  credit : ∀ u : ℝ, 0 ≤ u → u ≤ (1 - v.e) * v.G →
    (1 - v.μ) * v.h < v.P * (1 - v.read u)

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem tilt :
    (1 - (chart M).r) * (chart M).Z +
      (1 - (chart M).e) * (chart M).G * (1 - (chart M).Z) < (chart M).μ := by
  have hc := sub_pos.mpr (chart M).cu
  have he := sub_pos.mpr (chart M).eu
  have hi : (1 - (chart M).e) * (chart M).G =
      (1 - (Secant.low M).r) * (Secant.low M).W := by
    change _ = (1 - (chart M).r) * ((1 - (chart M).s) / (1 - (chart M).c))
    rw [Chart.G]
    field_simp
  rw [hi]
  apply lt_trans _ (Secant.strict M)
  have ht := mul_pos (Secant.low M).wp (mul_pos (mul_pos (Secant.low M).rp
    (Secant.low M).co) (Secant.low M).zp)
  change (1 - (Secant.low M).r) * (Secant.low M).Z + _ * (1 - (Secant.low M).Z) < _
  unfold Secant.Low.floor
  linarith only [ht]

theorem credit (u : ℝ) (hu : 0 ≤ u) (hh : u ≤ (1 - (chart M).e) * (chart M).G) :
    (1 - (chart M).μ) * (chart M).h < (chart M).P * (1 - (chart M).read u) := by
  have hz := RiseData.zp M
  have ht : (1 - (chart M).e) * (chart M).G ≤ FirstSlope.lowRatio M := by
    have he := sub_pos.mpr (chart M).eu
    have hc := sub_pos.mpr (chart M).cu
    have hs := sub_pos.mpr (chart M).su
    have hl : FirstSlope.lowRatio M = (1 - (chart M).s) / (1 - (chart M).c) := by
      change _ = (1 - s M / z M) / (1 - c M / z M)
      rw [one_sub_div hz.ne',one_sub_div hz.ne',div_div_div_cancel_right₀ hz.ne']
      rfl
    rw [hl,Chart.G]
    field_simp
    linarith only [(chart M).rp]
  have hr : (chart M).read u = FirstSlope.floor M u := by
    change (1 - R M / z M) * ((1 + P M / z M) * u / (1 + P M / z M * u)) = _
    have hm := add_pos_of_pos_of_nonneg hz (mul_nonneg (P_pos M).le hu)
    rw [FirstSlope.floor]
    field_simp
  rw [hr]
  change (1 - inverseMax M) * (h M / z M) < P M / z M * _
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hz]
  exact FirstSlope.compare M hu (hh.trans ht)

theorem gain : Gain (chart M) where
  square := by
    rw [energy]
    change (1 - inverseMax M) * (h M / z M)^2 <
      PeakReserve.cost (s M / z M * (P M / z M)) _
    rw [div_mul_div_comm,← sq,PeakReserve.homogeneous (RiseData.zp M)
      (mul_pos (RootFee.sp M) (P_pos M)).le (PeakReserve.gap_pos M).le,
      div_pow,← mul_div_assoc,div_lt_div_iff_of_pos_right (sq_pos_of_pos (RiseData.zp M))]
    exact PeakReserve.physical_gain M
  two := (ThirdFloor.product_loss M).trans (mul_lt_mul (Chord9.first_below M) (Chord9.second_below M).le
    (Chord9.right_good M).pos (chart M).sp.le)
  left := by
    have hz := RiseData.zp M
    change (h M / z M - R M / z M) * (h M / z M - P M / z M) <
      inverseMax M * (h M / z M) * (h M / z M - η M / z M)
    field_simp
    linarith only [ThirdFloor.keep_eta M]
  right := by
    have hz := RiseData.zp M
    change (k M / z M - R M / z M) * (k M / z M - P M / z M) <
      inverseMax M * (k M / z M) * (k M / z M - η M / z M)
    field_simp
    linarith only [PeakChord.keep M]
  tilt := tilt M
  credit := credit M

end SPR.N9.LowWindow
end
