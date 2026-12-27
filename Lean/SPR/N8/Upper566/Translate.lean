import SPR.N8.Upper566.Factors
import SPR.N8.Upper566.Signs

/-!
# Translated widths and contact spectra
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial Corridor566

namespace Reading.Valid

private theorem shift {u v r : ℝ} {p : ℝ[X]} {f : ℝ → ℝ}
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (hw : Middle.Width p) (hd : p.natDegree ≤ 3)
    (hf : ∀ t, r * p.eval (v + u * t) = u ^ 4 * f t) : Cubic f := by
  let a := p.coeff 0
  let b := p.coeff 1
  let c := p.coeff 2
  let d := p.coeff 3
  have ha : 0 ≤ a := hw.coeff _
  have hb : 0 ≤ b := hw.coeff _
  have hc : 0 ≤ c := hw.coeff _
  have he : 0 ≤ d := hw.coeff _
  let m := r / u ^ 4
  have hm : 0 < m := by unfold m; positivity
  refine ⟨⟨m * (a + b * v + c * v ^ 2 + d * v ^ 3), m * u * (b + 2 * c * v + 3 * d * v ^ 2),
    m * u ^ 2 * (c + 3 * d * v), m * u ^ 3 * d, by positivity, by positivity, by positivity,
    by positivity, fun t => ?_⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 hu.ne')
  rw [← hf, eval_eq_sum_range' (show p.natDegree < 4 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, b, c, d, m]
  field_simp
  ring

variable {R : Reading} (V : R.Valid)

include V

theorem width : Cubic V.scene.E :=
  shift R.unit_pos R.tp R.ep R.ew R.ed V.even_eq

theorem gap : Cubic V.scene.gap :=
  shift R.unit_pos R.tp R.op R.dw R.dd V.gap_eq

theorem spec (t : ℝ) :
    V.scene.P t = V.scene.X t * V.scene.F t + V.scene.T t * V.scene.h₀ t := by
  apply mul_left_cancel₀ (pow_ne_zero 8 R.unit_pos.ne')
  rw [← V.P_eq, V.upper, V.X_eq, V.T_eq, V.low_odd, V.hi_eq]
  ring

theorem S_eq (t : ℝ) : R.S (R.back t) = R.unit ^ 8 * V.scene.S t := by
  rw [V.below, V.X_eq, V.T_eq, V.lo_eq, V.low_odd, Scene.S]
  ring

theorem Q_eq (t : ℝ) : R.Q (R.back t) = R.unit ^ 8 * V.scene.Q t := by
  rw [Reading.Q, V.S_eq, V.T_eq, V.gap_eq, Scene.gap, Scene.S, Scene.Q]
  ring

theorem K_eq (t : ℝ) : R.K (R.back t) = R.unit ^ 8 * V.scene.K t := by
  rw [Reading.K, V.P_eq, V.T_eq, V.gap_eq, Scene.K]
  ring

end Reading.Valid

end
end SPR.N8.Upper566
