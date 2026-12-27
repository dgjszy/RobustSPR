import SPR.N9.FifthCut.Physical

/-!
# Remove the ninth mark and the fifth mark from the free estimate
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8
variable {D : Frame} (F : D.Fifth)

def outerAmp := (D.β-D.r)/(D.β-D.c)*((F.u-D.s)/(F.u-F.ξ))

def outerPrice := D.latePenalty*(D.pairGap/(D.β+D.pairGap-D.τ))

def innerTest :=
  outerPrice (D := D) + 2*Real.sqrt
    (Real.sqrt 3/2 * F.outerAmp * ((F.u-D.i)/(D.i-D.τ)) * outerPrice (D := D))

theorem outer_lower (hs : D.s < F.u) (hx : F.ξ < D.s) :
    0 < F.outerAmp ∧ F.outerAmp < F.amp := by
  have hh : firstRatio (D := D) < (F.v-D.r)/(F.v-D.c) := by
    rw [firstRatio,div_lt_div_iff₀ (sub_pos.mpr (cb (D := D))) (sub_pos.mpr F.cv)]
    linarith only [mul_pos (sub_pos.mpr (D.ra.trans (D.ab'.trans D.bc))) (sub_pos.mpr F.vb)]
  have hu : (F.u-D.s)/(F.u-F.ξ) < (F.v-D.s)/(F.v-F.ξ) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr F.xu) (sub_pos.mpr F.ξv)]
    linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr F.uv)]
  have hp := div_pos (sub_pos.mpr hs) (sub_pos.mpr F.xu)
  exact ⟨mul_pos ratio_pos hp,(mul_lt_mul hh hu.le hp
    (ratio_pos.trans hh).le).trans_eq (div_mul_div_comm ..)⟩

theorem outer_cost {q : ℝ} (h : D.FirstPart) (hq : D.γ < q) :
    0 < outerPrice (D := D) ∧ outerPrice (D := D) < lastRate (D := D) q := by
  have hv : D.β+D.pairGap < q := (add_lt_add_left D.βk _).trans (h.side.trans hq)
  have hk := D.τβ.trans (lt_add_of_pos_right _ h.even)
  refine ⟨mul_pos D.penalty_pos (div_pos h.even (sub_pos.mpr hk)),?_⟩
  apply mul_lt_mul_of_pos_left _ D.penalty_pos
  rw [div_lt_div_iff₀ (sub_pos.mpr hk) (sub_pos.mpr (hk.trans hv))]
  linarith only [mul_pos (sub_pos.mpr D.τβ) (sub_pos.mpr hv)]

end
end SPR.N9.Twelve.Frame.Fifth
