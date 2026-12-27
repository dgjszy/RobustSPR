import SPR.N8.Central.Normalize
import SPR.N8.Central.Price

/-!
# Even-product comparison at zero

Only a lower bound is needed for the value after removing the two squares.
No argument needs a strict gap between the last weak root and the last upper odd root.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem dh : A.d < A.h := A.dx.trans (A.xy.trans A.yh)
theorem dk : A.d < A.k := A.dx.trans A.xk
theorem id' : A.i < A.d := A.iv.trans A.vd
theorem ip : 0 < A.i := A.up.trans A.ui
theorem Np : 0 < A.N := A.dp.trans A.dN
theorem np : 0 < A.n := A.Np.trans A.Nn

theorem extrema (f : ℝ → ℝ) : f A.r * f A.α = f A.e * f A.p := by
  unfold Layout.e Layout.p
  rcases le_total A.r A.α with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm]
  · rw [max_eq_left h,min_eq_right h]

theorem mass_zero :
    A.mass * (A.u ^ 2 * A.v ^ 2) * A.N ≥ A.e * A.p * A.s * A.i * (A.h * A.k) * A.l := by
  have hz := A.zero
  rw [A.fact.factor,evenProduct] at hz
  simp only [sub_zero] at hz
  have h₁ := A.np
  have h₂ := A.Np
  have h₃ := A.pos
  have he := A.extrema id
  change A.r*A.α = A.e*A.p at he
  unfold mass P₀ U J
  rw [← he,sub_zero,sub_zero]
  field_simp
  linarith only [hz]

theorem mass_lower : A.deposit A.p A.i ≤ A.mass := by
  have h₁ := A.ep
  have h₂ := A.pp
  have h₃ := A.sp
  have h₄ := A.ip
  have h₅ := A.dp
  unfold Layout.deposit
  rw [div_le_iff₀ (mul_pos (pow_pos A.up 2) (pow_pos A.vp 2))]
  apply le_of_mul_le_mul_right _ A.Np
  refine le_trans ?_ A.mass_zero
  rw [sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul A.dh.le A.dk.le h₅.le (h₅.trans A.dh).le) (by positivity))
      A.Nl A.Np.le (by have := h₅.trans A.dh; have := h₅.trans A.dk; positivity)

theorem mass_short : A.e * A.p * A.s / A.u ≤ A.mass := by
  refine le_trans ?_ A.mass_lower
  unfold Layout.deposit
  have h₁ := A.up
  have h₂ := A.vp
  have h₃ := A.ep
  have h₄ := A.pp
  have h₅ := A.sp
  field_simp
  exact mul_le_mul A.ui.le (pow_le_pow_left₀ h₂.le A.vd.le 2) (sq_nonneg _) A.ip.le

end Data

end
end SPR.N8.Central
