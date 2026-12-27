import SPR.N9.Arc.First
import SPR.N9.Arc.Translate

/-!
# One pole estimate and two strict comparisons from the same first chord
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

namespace Line

variable {L} {q : ℝ[X]} (h : L.Line q)
include h

theorem prod : L.τ * L.y < L.c ^ 2 := by
  have ht := step_neg L.ab (L.by₀.trans L.yN)
  have hn := (coeff_bounds h.sheet.affine h.sheet.degree L.low.pos L.ab
    (h.positive L.low.pos)).1
  have ha := anchor L.low.pos L.ab L.τa L.by₀ (by linarith only [h.price,ht,hn])
  rw [pow_two]
  exact ha.trans (mul_lt_mul (L.ab.trans L.bc) L.bc.le L.high.pos (L.high.pos.trans L.bc).le)

theorem transported {u v : ℝ} (hu : L.b < u) (hv : u < v) (hy : v < L.y) :
    step u v L.y + growth u v q < step u v L.N := by
  have hτ := step_left L.ab L.first.pos L.τa
  have h₁ : step L.a L.b L.y + growth L.a L.b q < step L.a L.b L.N := by
    linarith only [h.price,hτ]
  have he := (price_iff L.ab L.by₀ L.yN (h.positive L.low.pos)
    (h.positive L.high.pos)).mp h₁
  have hp := L.high.pos.trans hu
  rw [price_iff hv hy L.yN (h.positive hp) (h.positive (hp.trans hv)),h.at_t,h.at_t]
  rw [h.at_t,h.at_t] at he
  exact shift L.ab hu hv hy L.yN (h.sheet.affine 1) he

end Line

end Layout

end
end SPR.N9.Arc

