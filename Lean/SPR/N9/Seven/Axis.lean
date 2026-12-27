import SPR.N9.Seven.Scale

/-!
# Track both physical amplitudes through all four corners
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

variable {g : ℝ} (h : L.Pole g)

theorem scale_gain : L.scale * L.gain = L.Y.coeff 4 := mul_div_cancel₀ _ L.sp.ne'
theorem fee_pos : 0 < L.F₁.coeff 4 := L.ok.top _ _

theorem upper (t : ℝ) :
    L.P.eval t * L.F₁.eval t = L.scale * (L.stage h).P.E t := by
  rw [L.ok.weak_eval,L.ok.edge_eval]
  change L.P.coeff 4 * ((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l))*
    (L.F₁.coeff 4 * ((t - L.ρ) * (t - L.π) * (t - L.γ) * (t - L.δ))) =
    L.scale * ((t - L.r) * (L.s - t) * (L.h - t) * (L.l - t) *
      (L.π - t) * (L.γ - t) * (L.δ - t) * (t - L.ρ))
  unfold scale
  ring

theorem lower (t : ℝ) : t * L.Y.eval t * L.H.eval t =
    -(L.scale * (L.stage h).T t * (L.stage h).H t) := by
  rw [L.ok.weak_eval,L.ok.edge_eval]
  change t * (L.Y.coeff 4 * ((t - L.c) * (t - L.d) * (t - L.j) * (t - L.z)))*
    (L.H.coeff 4 * ((t - L.η) * (t - L.B) * (t - L.N) * (t - L.o))) =
    -(L.scale * (t * (L.d - t) * (L.j - t) * (t - L.c) * (L.z - t))*
      (L.gain * L.H.coeff 4 * (L.B - t) * (L.N - t) * (L.η - t) * (L.o - t)))
  rw [← L.scale_gain]
  ring

theorem even (t : ℝ) :
    L.P.eval t * L.E.eval t = L.scale * ((L.stage h).X t * (L.E.eval t / L.F₁.coeff 4)) := by
  rw [L.ok.weak_eval]
  change L.P.coeff 4 * ((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l)) * L.E.eval t =
    L.scale * ((L.r - t) * (L.s - t) * (L.h - t) * (L.l - t) * (L.E.eval t / L.F₁.coeff 4))
  have hp := L.fee_pos
  unfold scale
  field_simp
  ring

theorem odd (t : ℝ) :
    t * L.Y.eval t * L.V.eval t = -(L.scale * (L.stage h).T t * (L.gain * L.V.eval t)) := by
  rw [L.ok.weak_eval]
  change t * (L.Y.coeff 4 * ((t - L.c) * (t - L.d) * (t - L.j) * (t - L.z))) * L.V.eval t =
    -(L.scale * (t * (L.d - t) * (L.j - t) * (t - L.c) * (L.z - t)) * (L.gain * L.V.eval t))
  rw [← L.scale_gain]
  ring

end Frame

end
end SPR.N9.Seven

