import SPR.N8.TailPeak.Budget

/-!
# Using the chord to remove the rate at the last odd root
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def roof (U g : ℝ) :=
  U * (P.p₀ * P.ℓ + (P.ℓ + (3 - P.e)) * (P.ℓ - P.p₀ + 1))+
    (g * (P.ℓ - P.p₀ + 1) - P.p₀ * P.ℓ) * P.V 4

theorem roof_neg {U g : ℝ} (hu : 0 < U) (hc : U < P.curve) (hg : 2 ≤ g)
    (hs : g < P.slope) (ht : 5 / 2 ≤ P.G) (hl : P.j * P.t < P.h * P.l) : P.roof U g < 0 := by
  obtain ⟨he,hv,hh⟩ := P.budget hu hc hg hs ht
  have ht : P.G*(P.ℓ-P.p₀+1) < P.p₀*P.ℓ := by
    have := sub_pos.mpr P.jt
    have := sub_pos.mpr P.ht
    have := sub_pos.mpr P.tl
    unfold G p₀ ℓ
    field_simp
    linarith only [mul_lt_mul_of_pos_left hl P.pos]
  unfold charge at hh
  have ha : U < P.V 4 := by
    apply lt_of_mul_lt_mul_left _ P.gp'.le
    linarith only [hh,mul_pos hu (show 0 < 3-P.e+P.ℓ by linarith only [he,P.ℓp]),
      mul_pos (show 0 < g by linarith only [hg]) hv]
  unfold roof
  have hb := mul_lt_mul_of_pos_right ht (sub_pos.mpr ha)
  rcases le_total 0 (P.ℓ-P.p₀+1) with hn|hn
  · linarith only [hb,mul_le_mul_of_nonneg_right hh.le hn]
  · have hp : 0 < P.p₀ := div_pos P.pos (sub_pos.mpr P.ht)
    linarith only [mul_lt_mul_of_pos_left ha (mul_pos hp P.ℓp),
      mul_nonpos_of_nonneg_of_nonpos
        (show 0 < U*(P.ℓ+(3-P.e))+g*P.V 4 from add_pos
          (mul_pos hu (by linarith only [P.ℓp,he])) (mul_pos (by linarith only [hg]) hv)).le hn]

end Point

end
end SPR.N8.TailPeak
