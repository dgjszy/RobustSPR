import SPR.N9.Anchor.Distance
import SPR.N9.Anchor.Read

/-!
# The lower odd reading is more expensive than the second position
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

theorem odds_eq : 1 + L.odds = L.H.eval L.τ / L.G.eval L.τ := by
  have he : L.G.eval L.τ = L.H.eval L.τ - L.H₀.eval L.τ := eval_sub _ _ _
  unfold odds
  have h := L.Gτ
  field_simp
  linarith only [he]

theorem gain_eq : 1 + L.gain = L.E.eval L.τ / (-L.F₀.eval L.τ) := by
  have he : L.E.eval L.τ = L.F.eval L.τ - L.F₀.eval L.τ := eval_sub _ _ _
  unfold gain
  have h := neg_pos.mpr L.F₀τ
  have hn := L.F₀τ.ne
  field_simp
  linarith only [he]

private theorem three (t : ℝ) :
    L.H.eval t = (L.ξ - t) * (L.H.coeff 4 * (L.A - t) * (L.N - t) * (L.W - t)) := by
  rw [L.valid.edge_eval]
  unfold H ξ A N W
  ring

private theorem h_cost : (L.ξ - L.η) * L.H.eval L.τ ≥ (L.ξ - L.τ) * L.H.eval L.η := by
  have he := L.τa.trans (L.aρ.trans L.ρη)
  have ha := L.ηξ.trans (L.ξπ.trans (L.πb.trans (L.bu.trans L.uA)))
  have hn := L.ηξ.trans (L.ξπ.trans (L.πb.trans (L.bu.trans L.uN)))
  have hw := L.ηξ.trans (L.ξπ.trans (L.πb.trans (L.bp.trans L.pW)))
  have hp : 0 < L.H.coeff 4 := L.valid.top _ _
  have h₁ := sub_pos.mpr L.ηξ
  have h₂ := sub_pos.mpr L.τξ
  rw [L.three,L.three,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h₂.le
  apply mul_le_mul_of_nonneg_left _ h₁.le
  have := sub_pos.mpr ha
  have := sub_pos.mpr hn
  have := sub_pos.mpr hw
  have := sub_pos.mpr (he.trans ha)
  have := sub_pos.mpr (he.trans hn)
  gcongr

theorem expensive : L.price < L.odds := by
  have hτ := L.τa.trans (L.aρ.trans L.ρη)
  have h := L.valid.width_mono true L.τp hτ.le
  have hh : L.G.eval L.τ ≤ L.H.eval L.η := by
    have he : L.G.eval L.η = L.H.eval L.η - L.H₀.eval L.η := eval_sub _ _ _
    have hz : L.H₀.eval L.η = 0 := L.valid.root _ _ _
    rw [hz,sub_zero] at he
    exact h.trans he.le
  have hs := (mul_le_mul_of_nonneg_left hh (sub_pos.mpr L.τξ).le).trans L.h_cost
  have hb : (L.η - L.τ) / (L.ξ - L.η) ≤ L.odds := by
    have he : (L.ξ - L.τ) / (L.ξ - L.η) ≤ 1 + L.odds := by
      rw [L.odds_eq,div_le_div_iff₀ (sub_pos.mpr L.ηξ) L.Gτ,mul_comm (L.H.eval _)]
      exact hs
    rw [show (L.ξ - L.τ) / (L.ξ - L.η) = 1 + (L.η - L.τ) / (L.ξ - L.η)
      by have := sub_pos.mpr L.ηξ; field_simp; ring] at he
    exact le_of_add_le_add_left he
  refine lt_of_lt_of_le ?_ hb
  have hη := L.aρ.trans L.ρη
  have hξ := L.ξπ.trans L.πb
  rw [price,div_lt_div_iff₀ (sub_pos.mpr L.ab) (sub_pos.mpr L.ηξ)]
  have hu := sub_pos.mpr L.τa
  have hv := sub_pos.mpr L.ηξ
  have hs : L.ξ - L.η < L.b - L.a := sub_lt_sub hξ hη
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hη L.τ) hv).trans
    (mul_lt_mul_of_pos_left hs (sub_pos.mpr hτ))

end Frame

end
end SPR.N9.Anchor

