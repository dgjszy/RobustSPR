import SPR.N9.Fold.Bound
import SPR.N9.Fold.LowCell
import SPR.N9.Fold.HighCell

/-!
# The same lowered price and a concave endpoint for the angle
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

def foldRate := P.p * (P.p + P.b) * (P.p + P.boundH) /
    (P.q * (P.q + P.b) * (P.q + P.boundH)) *
    ((1 + P.Y * P.q) / (1 + P.Y * P.p)) ^ 3

def foldRoot := if P.highB then approx P.Y else P.s

theorem approx_le : approx P.Y ≤ P.s := by
  have hy := P.Yp
  rw [approx,div_le_iff₀ (by positivity),← P.ss]
  linarith only [mul_nonneg P.sp.le (by positivity : 0 ≤ (1 - P.s) ^ 4)]

theorem foldRoot_le : P.foldRoot ≤ P.s := by
  unfold foldRoot
  split
  · exact P.approx_le
  exact le_rfl

theorem yscale {x : ℝ} (hx : 0 < x) : 0 < 1 + P.Y * x :=
  add_pos one_pos (mul_pos P.Yp hx)

namespace Up
variable {P} (u : P.Up)
include u

theorem foldRate_le : P.foldRate ≤ P.ω := by
  have hf : (P.p + P.boundH) / (P.q + P.boundH) ≤ (P.p + P.h) / (P.q + P.h) := by
    rw [div_le_div_iff₀ (add_pos P.qp P.hbase) (add_pos P.qp P.hp)]
    linarith only [mul_pos (sub_pos.mpr u.g.base_lt) (sub_pos.mpr P.pq)]
  have hm : (1 + P.Y * P.q) / (1 + P.Y * P.p) ≤ (1 + P.μ * P.q) / (1 + P.μ * P.p) := by
    rw [div_le_div_iff₀ (P.yscale P.pp) (P.scalar P.pp)]
    linarith only [mul_pos (sub_pos.mpr u.g.gain_lt) (sub_pos.mpr P.pq)]
  have he := (div_pos (mul_pos P.pp (add_pos P.pp P.bp))
    (mul_pos P.qp (add_pos P.qp P.bp))).le
  apply le_trans _ P.bound3
  rw [foldRate,factor3,pi,pi,← div_mul_div_comm,
    ← div_mul_div_comm (P.p * (P.p + P.b)) (P.q * (P.q + P.b)) (P.p + P.h)]
  have ht := (div_pos (P.yscale P.qp) (P.yscale P.pp)).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf he) (pow_le_pow_left₀ ht hm 3)
    (pow_nonneg ht 3) (mul_nonneg he (div_pos (add_pos P.pp P.hp) (add_pos P.qp P.hp)).le)

theorem prices :
    P.cheap P.foldRate 0 P.rZ P.rC ∨ P.cheap P.foldRate P.b P.rZ P.rC := by
  rcases u.g.ends u.foldRate_le (P.ra.trans P.ab).le with h|h
  · exact .inl (u.lower_price le_rfl h)
  exact .inr (u.lower_price P.bp.le h)

theorem lower_angle {H : ℝ} (hp : 0 < H) (he : P.anglePolynomial P.s H < 0) :
    P.anglePolynomial P.foldRoot H < 0 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr P.foldRoot_le)
    (mul_pos (add_pos u.rc0 hp) (add_pos_of_nonneg_of_pos u.rz0 P.bp)).le
  have h₂ := mul_nonneg (sub_nonneg.mpr P.foldRoot_le)
    (mul_pos (mul_pos (sub_pos.mpr P.b1) hp) (sub_pos.mpr u.gap.pos)).le
  unfold anglePolynomial at *
  linarith only [h₁,h₂,he]
end Up
end
end SPR.N9.Plane.Data
