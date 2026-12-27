import SPR.N8.Vertical.Ordinary
import SPR.N8.Vertical.Transform
import SPR.N8.Vertical.Intervals
import SPR.N8.Horizontal.Cancel

/-!
# Two vertical windows, with powers four and three kept separate
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem pair_price {z t m n r v : ℝ} (hz : -1 ≤ z) (ht : -1 ≤ t)
    (hv : den F z ^ 8 * r = S.eval P.d * v)
    (he : P.m₀ * P.q * (third P.toLayout (arg P.toLayout F z) * arg P.toLayout F z) *
      upper P.toLayout (arg P.toLayout F t) * m < r * n) :
    weak F 1 z * actual F 1 t * (den F z ^ 4 * m) < v * (den F t ^ 4 * n) := by
  have h₁ := row (F := F) hz
  have h₂ := row (F := F) ht
  have hx := p.toProjection.weak_form (show 1+F.s*z ≠ 0 from h₁.ne')
  have hy := p.toProjection.actual_form (show 1+F.s*t ≠ 0 from h₂.ne')
  have ha : S.eval P.d = P.m₀*P.q*(third P.toLayout P.d*P.d)*upper P.toLayout P.d := by
    rw [P.at_d]
    ac_rfl
  exact Horizontal.scale_window h₁ h₂ P.pos_d hx hy ha hv he

theorem window₁ (he : P.q * upper P.toLayout P.s < P.D.eval P.s)
    (z : ℝ) (hz : 0 ≤ z) (ht : F.k * z < 1) :
    weak F 1 z * actual F 1 (1 / F.k) * (1 + F.s * z) ^ 4 <
      C.value 1 z * (1 + F.s * (1 / F.k)) ^ 4 := by
  have h₁ := neg_one_lt_zero.trans_le hz
  have h₂ := neg_one_lt_zero.trans (one_div_pos.mpr F.kp)
  have hp := (row (F := F) h₁.le).ne'
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ ht
  have hx := P.from_s hu hv he
  rw [← p.toProjection.near_root] at hx
  have hq := p.pair_price (m := 1) (n := 1) h₁.le h₂.le
    (p.residual_form (show 1+F.s*z ≠ 0 from hp)) (by simpa only [mul_one] using! hx)
  simpa only [mul_one,den] using hq

theorem window₀ (he : P.q * upper P.toLayout P.h < P.D.eval P.h)
    (μ : ℝ) (hm : 0 ≤ μ) (ht : μ < 1) :
    weak F 1 (-μ) * actual F 1 (-1) * ((1 - F.s * μ) * (1 - F.s * F.O * μ) ^ 3) <
      F.square 1 (-μ) * ((1 - F.s) * (1 - F.s * F.O) ^ 3) := by
  have h₁ := neg_lt_neg ht
  have h₂ := (row (F := F) h₁.le).ne'
  have h₃ : F.k*(-μ) < 1 := (mul_nonpos_of_nonneg_of_nonpos F.kp.le
    (neg_nonpos.mpr hm)).trans_lt zero_lt_one
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ h₃
  have hx := P.from_h hu hv he
  rw [← p.toProjection.far_root] at hx
  have hq := p.pair_price h₁.le le_rfl (p.square_form (show 1+F.s*(-μ) ≠ 0 from h₂)) hx
  have mul (z : ℝ) (hz : -1 ≤ z) :
      den F z^4*arg P.toLayout F z^3 = den F z*(P.d*(1+F.s*F.O*z))^3 := by
    rw [← p.toProjection.scaled hz]
    ring
  rw [mul _ h₁.le,mul _ le_rfl] at hq
  apply lt_of_mul_lt_mul_left _ (pow_pos P.dp 3).le
  simp only [den,mul_neg,mul_one,← sub_eq_add_neg,mul_pow] at hq
  convert hq using 1 <;> ring

end Mapped

end
end SPR.N8.Vertical
