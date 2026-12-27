import SPR.N9.FreeRows.Reading

/-!
# Common elimination before using the signs of the two late poles
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

private theorem multiply_touch {b f : Bool} {t : ℝ}
    (hz : V.Touch b f t) (hx : V.ξ < t) (ha : t ≠ V.A) :
    V.three t * (V.G * ((t + V.τ) * (t - V.ξ)) * V.late b t) +
      V.toll b t * V.weak t * ((t - V.α) * V.face f t) = 0 := by
  have ht := V.αr.trans (V.rρ.trans (V.ρη.trans (V.ηξ.trans hx)))
  rw [← V.odd_balance b hx,← V.even_balance f ht ha]
  unfold Touch at hz
  linear_combination V.toll b t * hz

/-- All five contacts share the same two - pole function and gain. -/
theorem combined {b f : Bool} {t : ℝ} (hz : V.Touch b f t)
    (hx : V.ξ < t) (hc : V.c < t) (ha : t ≠ V.A)
    (hh : V.h ≠ t) (hl : t < V.l) :
    V.J t * V.late b t + V.χ t * V.toll b t * V.face f t = 0 := by
  have he := V.multiply_touch hz hx ha
  have hξ := sub_pos.mpr hx
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_ne_zero.mpr hh
  have h₃ := sub_pos.mpr hl
  have h₄ : 0 < t + V.τ := by
    have hh' := V.ωα.trans (V.αr.trans (V.rρ.trans (V.ρη.trans (V.ηξ.trans hx))))
    linarith only [V.τω,hh']
  have hG : 0 < V.G := V.gain_pos _
  unfold J χ U
  unfold three weak at he
  field_simp
  linear_combination V.baseGain * he


end SPR.N9.FreeRate.View
end
