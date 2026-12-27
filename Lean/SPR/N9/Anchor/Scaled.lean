import SPR.N9.Anchor.Width
import SPR.N9.Anchor.Rate
import SPR.N9.Anchor.Cap

/-!
# Normalized reciprocal distances for the final scalar estimate
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

private theorem step_eq {e : ℝ} (he : L.b < e) :
    (L.b - L.τ) * (1 / (L.b - e)) = -(1 / L.m e - 1) := by
  have := sub_pos.mpr he
  have hh := sub_ne_zero.mpr he.ne
  unfold m
  field_simp
  ring

theorem normalized :
    1 / L.m L.s ≤ 2 + L.x + L.y + 2 * (1 / L.m L.u - 1) + (1 / L.m L.v - 1 / L.m L.h) +
      (1 / L.m L.v - 1 / L.m L.l) + 2 * (1 / L.m L.p - 1) + 2 * (1 / L.m L.q - 1) := by
  have he := mul_le_mul_of_nonneg_left L.relative (sub_nonneg.mpr L.τb.le)
  have h : (L.b - L.τ) * (1 / (L.b - L.r)) = 1 + L.x := by
    have := sub_pos.mpr L.rb
    unfold x
    field_simp
    ring
  have hh : (L.b - L.τ) * (L.E.derivative.eval L.b / L.E.eval L.b) = L.y :=
    (mul_div_assoc _ _ _).symm
  rw [mul_left_comm (L.b - L.τ) 2] at he
  simp only [mul_add,L.step_eq L.bu,L.step_eq L.bv,L.step_eq L.bp,L.step_eq L.bq,
    L.step_eq L.bs,L.step_eq L.bh,L.step_eq L.bl,h,hh] at he
  linarith only [he]

theorem upper :
    L.α * (1 / L.m L.s) * L.κ ≤ (3 + L.x * L.m L.u) * (L.m L.h * L.m L.l) := by
  have ha := L.α_pos
  have hs := L.mp L.bs
  exact (mul_le_mul_of_nonneg_left L.κ_bound
    (mul_pos ha (one_div_pos.mpr hs)).le).trans
    (cap (L.mp L.bu) (L.ml L.bu) (L.mm L.bu L.uv) (L.mm L.bv L.vh)
      (L.mm L.bv L.vl) (L.mp L.bp) (L.ml L.bp) (L.mp L.bq) (L.ml L.bq)
      L.x_pos ha L.width.1 L.width.2 L.normalized)

end Frame

end
end SPR.N9.Anchor

