import SPR.N8.Bounds445.Peak
import SPR.N8.Bounds445.Window

/-!
# Shared denominator in the projection and terminal cubic estimates
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

variable (S : Window445.Sample P)

def volume := S.β ^ 2 * S.β * ((1 + P.r) * P.G.t ^ 2 * P.G.J)

def terms (P : Profile) (c : ℝ) := P.G.U * (P.G.i * P.M) * (1 - c) ^ 3

def reserveY := P.M ^ 2 * (1 - S.Y)

theorem volumeP : 0 < volume S :=
  mul_pos (mul_pos (sq_pos_of_pos S.bp) S.bp)
    (mul_pos (mul_pos (add_pos zero_lt_one P.rpos) (sq_pos_of_pos P.G.tpos)) P.G.Jpos)

theorem reserveYP : 0 < reserveY S :=
  mul_pos (sq_pos_of_pos P.Mp) (sub_pos.mpr S.Y1)

theorem termsN (P : Profile) (c : ℝ) (hc : c ≤ 1) : 0 ≤ terms P c :=
  mul_nonneg (mul_pos P.G.Up (mul_pos P.G.ip P.Mp)).le
    (pow_nonneg (sub_nonneg.mpr hc) _)

theorem convertFactor (c : ℝ) :
    S.factor * ((1 - c) ^ 3 / S.β ^ 2) * volume S = P.lam₀ * terms P c := by
  have hb := S.bp
  have hs := P.G.sp
  have ht := P.G.tpos
  have hj := P.G.Jpos
  unfold Window445.Sample.factor volume terms
  rw [s]
  field_simp

theorem cubic₀ (V : Conditions P) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : c ^ 3 ≤ S.D₁) :
    (2 * P.xp - S.β * P.G.v) * volume S ≤ P.lam₀ * terms P c := by
  rw [← convertFactor S]
  apply mul_le_mul_of_nonneg_right _ (volumeP S).le
  exact sub_le_iff_le_add'.mpr (S.project_cube (V.sample S) hc hc' hd)

theorem dual₀ (V : Conditions P) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : c ^ 3 ≤ S.debit) :
    reserveY S * volume S ≤ P.lam₀ *
      (P.late * (P.M + P.G.U) * volume S + reserveY S * terms P c) := by
  have he := mul_le_mul_of_nonneg_right (S.dual_cube (V.sample S) hc hc' hd)
    (volumeP S).le
  unfold reserveY
  linear_combination he + ((1 - S.Y) * P.M ^ 2) * convertFactor S c

theorem adjust₀ {m a : ℝ} (hm : m ≤ P.M) (hm' : 0 ≤ m) (ha : a ≤ m ^ 2 * (1 - S.Y)) :
    a * (P.M + P.G.U) ≤ reserveY S * (m + P.G.U) := by
  apply le_trans (mul_le_mul_of_nonneg_right ha (add_pos P.Mp P.G.Up).le)
  unfold reserveY
  rw [mul_right_comm, mul_right_comm (P.M ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr S.Y1.le)
  linarith only [mul_nonneg (mul_nonneg hm' P.Mp.le) (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm' hm 2) P.G.Up.le]

/-- Reducing the weight and its associated displacement together
requires the comparison in adjust₀. The shared divisor can then shrink. -/
theorem dual₁ (V : Conditions P) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : c ^ 3 ≤ S.debit) {a d m : ℝ} (ha : 0 ≤ a) (hd' : 0 ≤ d)
    (he : d ≤ volume S) (hf : a * (P.M + P.G.U) ≤ reserveY S * (m + P.G.U)) :
    a * d ≤ P.lam₀ * (P.late * (m + P.G.U) * d + a * terms P c) := by
  apply le_of_mul_le_mul_right _ (mul_pos (reserveYP S) (volumeP S))
  have h₁ := mul_le_mul_of_nonneg_left (dual₀ S V hc hc' hd) (mul_nonneg ha hd')
  have h₂ := mul_le_mul_of_nonneg_right hf
    (mul_nonneg (mul_nonneg (mul_nonneg P.lamp.le P.late_nn) hd') (volumeP S).le)
  have h₃ := mul_le_mul_of_nonneg_right he (mul_nonneg
    (mul_nonneg (mul_nonneg ha (reserveYP S).le) P.lamp.le) (termsN P c hc'))
  linarith only [h₁, h₂, h₃]

end Fits

end
end SPR.N8.Bounds445
