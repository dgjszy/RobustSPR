import SPR.N8.Radius.Scale

/-!
# Writing the two inequalities in inverse-distance coordinates
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem rebuild :
    (P.h ^ 3 / (P.j - P.h) + P.l ^ 3 / (P.l - P.j)) / (P.t * (P.l - P.h)) =
    (P.p₀ - 1) ^ 3 * P.G * P.ℓ / (P.p₀ * (P.G - P.p₀) * (P.p₀ + P.ℓ)) +
    (P.ℓ + 1) ^ 3 * P.p₀ * P.G / (P.ℓ * (P.G + P.ℓ) * (P.p₀ + P.ℓ)) := by
  have hp := zero_lt_one.trans P.p₀p
  have hg := P.gp'
  have hl := P.ℓp
  have ht := P.pos
  have hh := sub_pos.mpr P.p₀G
  have i : P.h = P.t*(P.p₀-1)/P.p₀ := by
    rw [eq_div_iff hp.ne']
    unfold p₀
    linarith only [div_mul_cancel₀ P.t (sub_pos.mpr P.ht).ne']
  have j : P.j = P.t*(P.G-1)/P.G := by
    rw [eq_div_iff hg.ne']
    unfold G
    linarith only [div_mul_cancel₀ P.t (sub_pos.mpr P.jt).ne']
  have l : P.l = P.t*(P.ℓ+1)/P.ℓ := by
    rw [eq_div_iff hl.ne']
    unfold ℓ
    linarith only [div_mul_cancel₀ P.t (sub_pos.mpr P.tl).ne']
  have x : P.j-P.h = P.t*(P.G-P.p₀)/(P.p₀*P.G) := by rw [i,j]; field_simp; ring
  have y : P.l-P.j = P.t*(P.G+P.ℓ)/(P.ℓ*P.G) := by rw [l,j]; field_simp; ring
  have z : P.l-P.h = P.t*(P.p₀+P.ℓ)/(P.ℓ*P.p₀) := by rw [l,i]; field_simp; ring
  rw [x,y,z,i,l]
  field_simp

end
end SPR.N8.Radius
