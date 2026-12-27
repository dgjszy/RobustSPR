import SPR.N8.Vertical.Distances
import SPR.N8.Vertical.Support

/-!
# Distances to the remaining two weak roots
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

open Horizontal (chi)

variable {b : ℝ} {t : ℂ} (r : Round P.c P.d F.s b t)

include r

theorem end_radius :
    (b ^ 2 + F.s ^ 2) * (‖aeval t (Sheets.linear P.r)‖*‖aeval t (Sheets.linear P.j)‖) ≤
      (P.d - P.r) * (P.j - P.d) * Real.sqrt (b ^ 2 + F.s ^ 2) * Real.sqrt (b ^ 2 + F.h ^ 2) := by
  obtain ⟨hr,ho,hj,hj'⟩ := p.weak_bound
  have h₁ := sub_pos.mpr (P.rc.trans P.cd)
  have h₂ := sub_pos.mpr P.dj
  have h₃ : 0 < chi P.c P.d P.j := zero_lt_one.trans hj
  have ha := r.linear_sq (P.rc.trans P.cd).ne
  have hb := r.linear_sq P.dj.ne'
  have hl : F.s*chi P.c P.d P.r ≤ F.s :=
    mul_le_of_le_one_right F.sp.le (ho.trans F.ot).le
  have he := ha.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (mul_pos F.sp hr).le hl 2) (b^2)) (sq_nonneg _))
  have hv := hb.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (mul_pos F.sp h₃).le hj'.le 2) (b^2)) (sq_nonneg _))
  have hx := mul_le_mul he hv (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ b^2+F.s^2),
    Real.sq_sqrt (by positivity : 0 ≤ b^2+F.h^2),sub_sq_comm P.d P.r]
  rw [pow_two (b^2+F.s^2)]
  convert hx using 1 <;> ac_rfl

end Mapped

end
end SPR.N8.Vertical
