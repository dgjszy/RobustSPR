import SPR.N8.Horizontal.Ordinary
import SPR.N8.Horizontal.Intervals
import SPR.N8.Horizontal.Transform
import SPR.N8.Horizontal.Cancel

/-!
# The exact left and right windows including their common pole
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Infinity Projection

namespace Mapped

variable {S Q : ℝ[X]} {P : Data S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem pair_price {z t m n r v : ℝ} (hz : -1 ≤ z) (ht : -1 ≤ t)
    (hv : den F z ^ 8 * r = Q.eval P.d * v)
    (he : S.coeff 8 * even P.toLayout (arg P.toLayout F z) *
      upper P.toLayout (arg P.toLayout F t) * m < r * n) :
    F.left z * F.right t * (den F z ^ 4 * m) < v * (den F t ^ 4 * n) := by
  have h₁ := row (F := F) hz
  have h₂ := row (F := F) ht
  have hx : den F z^4*even P.toLayout (arg P.toLayout F z) =
      even P.toLayout P.d*F.left z := by
    simpa only [Form,weak,Frame.left,den,arg,one_mul] using
      p.toProjection.weak_form (show 1+F.s*z ≠ 0 from h₁.ne')
  have hy : den F t^4*upper P.toLayout (arg P.toLayout F t) =
      upper P.toLayout P.d*F.right t :=
    p.toProjection.actual_form (show 1+F.s*t ≠ 0 from h₂.ne')
  exact scale_window h₁ h₂ P.pos_d hx hy P.at_d hv he

theorem window₁ (he : P.f * upper P.toLayout P.s < P.E.eval P.s)
    (z : ℝ) (hz : 0 ≤ z) (ht : F.k * z < 1) :
    F.left z * F.right (1 / F.k) * (1 + F.s * z) ^ 4 <
      F.ceiling 1 z * (1 + F.s * (1 / F.k)) ^ 4 := by
  have h₁ := neg_one_lt_zero.trans_le hz
  have h₂ := neg_one_lt_zero.trans (one_div_pos.mpr F.kp)
  have hp := (row (F := F) h₁.le).ne'
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ ht
  have hx := P.from_s hu hv he
  rw [← p.toProjection.near_root] at hx
  have hq := p.pair_price (m := 1) (n := 1) h₁.le h₂.le (p.s_form (show 1+F.s*z ≠ 0 from hp))
    (by simpa only [mul_one] using! hx)
  simp only [mul_one,den] at hq
  exact hq.trans_le (mul_le_mul_of_nonneg_right (C.ceiling zero_le_one hz) (by positivity))

theorem window₀ (he : P.f * upper P.toLayout P.h < P.E.eval P.h)
    (μ : ℝ) (hm : 0 ≤ μ) (ht : μ < 1) :
    F.left (-μ) * F.right (-1) * (1 - F.s * F.O * μ) ^ 4 <
      F.square 1 (-μ) * (1 - F.s * F.O) ^ 4 := by
  have h₁ := neg_lt_neg ht
  have h₂ := (row (F := F) h₁.le).ne'
  have h₃ : F.k*(-μ) < 1 := (mul_nonpos_of_nonneg_of_nonpos F.kp.le
    (neg_nonpos.mpr hm)).trans_lt zero_lt_one
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ h₃
  have hx := P.from_h hu hv he
  rw [← p.toProjection.far_root] at hx
  have hq := p.pair_price h₁.le le_rfl (p.q_form (show 1+F.s*(-μ) ≠ 0 from h₂)) hx
  rw [← mul_pow,← mul_pow,mul_comm (den F (-μ)),mul_comm (den F (-1)),
    p.toProjection.scaled h₁.le,p.toProjection.scaled le_rfl,mul_neg,mul_neg,mul_one,
    ← sub_eq_add_neg,← sub_eq_add_neg,mul_pow,mul_pow] at hq
  apply lt_of_mul_lt_mul_left _ (pow_pos P.dp 4).le
  convert hq using 1 <;> simp only [mul_assoc,mul_comm]

end Mapped

end
end SPR.N8.Horizontal
