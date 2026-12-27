import SPR.N9.Diagonal.Reserve

/-!
# A single positive-pole residue controls the entire tail
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem large (t : Pin L.D 8 false) : 2*(L.z-L.y) < L.δ := by
  have ha := L.aα.trans L.αi₀
  have hk := L.valid.upper true false (by decide : (0 : Fin 4) < 1)
  change L.i₀ < L.k₀ at hk
  have hz : L.z < L.o₀ :=
    (t.left 8 (by decide) (by decide)).trans (t.before true false 3 (by decide) (by decide))
  unfold δ
  linarith only [ha,hk,hz,L.bc,L.cu,L.uv,L.vd,L.yj,L.wγ,L.γn₀,L.wy]

private theorem poly {l y z : ℝ} (hy : 0 < y) (h : y < l) (hz : 3 * l < z) :
    z^2*(2*l+y)*(l-y) <
      2*l*(l+y)*(z-l)^2 + 2*(2*(z-y)-l)*(l-y)^2*(l+y) := by
  have hl := hy.trans h
  have hu := sub_pos.mpr h
  have hv := sub_pos.mpr hz
  have hr : 0 < y * (3*l^3+3*l^2*y+10*l*y^2+4*(l-y)*y^2+
      (z-3*l)*(10*l^2+2*l*y+4*y^2)+(z-3*l)^2*(3*l+y)) := by positivity
  linarith only [hr]

/-- After the two final contacts are retained, even the positive residue
alone is smaller than the square of the distance to the pole. -/
theorem residue (t : Pin L.D 8 false) :
    (L.l+L.g)*(L.l-L.y)^2 < L.l*(L.z-L.l)^2 := by
  have h₁ := mul_lt_mul_of_pos_right L.upper_scale (sub_pos.mpr L.yl)
  have h₂ := poly L.last.pos L.yl L.extend_l
  have h₃ := mul_lt_mul_of_pos_right (L.large t)
    (mul_pos (sq_pos_of_pos (sub_pos.mpr L.yl)) (add_pos L.pos_l L.last.pos))
  apply lt_of_mul_lt_mul_right _ (add_pos L.pos_l L.last.pos).le
  unfold g
  linarith only [h₁,h₂,h₃]

end
end SPR.N9.Diagonal.Layout

