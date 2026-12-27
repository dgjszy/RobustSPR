import SPR.N9.NearTable.Concave

/-!
# Eliminating the positive residue by a single weighted sum
-/

noncomputable section
namespace SPR.N9.NearLine

variable {X I V g z E D P R : ℝ}

theorem joint (hx : 0 < X) (hi : 0 < I) (hv : 0 < V) (hh : 0 < D + E)
    (a : X * (z - g) * (D + E) < V * (D + g))
    (b : I * g * (D + E) < V * (E - g)) :
    I * (X * z * (D + E) - V * D) - V * V - V * X * (E - z) < 0 := by
  apply lt_of_mul_lt_mul_left _ hh.le
  have h₁ := mul_lt_mul_of_pos_left a (add_pos (mul_pos hi hh) hv)
  have h₂ := mul_lt_mul_of_pos_left b (add_pos (mul_pos hx hh) hv)
  linarith only [h₁,h₂]

theorem eliminate (hx : 0 < X) (hi : 0 < I) (hv : 0 < V)
    (gp : 0 < g) (gz : g < z) (ze : z < E) (hp : 0 < P) (hd : P < D)
    (a : X * (E - g) * (z - g) < R) (b : R * (P + E) < V * (E - g) * (P + g))
    (c : D * I * g * (P + g) < R * P) :
    I * (X * z * (D + E) - V * D) - V * V - V * X * (E - z) < 0 := by
  have ep := gp.trans (gz.trans ze)
  have dp := hp.trans hd
  have gh := sub_pos.mpr (gz.trans ze)
  have hh := add_pos hp ep
  have hf := add_pos dp ep
  have ha := mul_pos hv gh
  apply joint (g := g) hx hi hv hf
  · have h₁ : X * (z - g) * (P + E) < V * (P + g) := by
      apply lt_of_mul_lt_mul_left _ gh.le
      linarith only [mul_lt_mul_of_pos_right a hh,b]
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [mul_lt_mul_of_pos_right h₁ hf,
      mul_pos hv (mul_pos (sub_pos.mpr hd) gh)]
  · have h₂ : D * I * g * (P + E) < V * (E - g) * P := by
      apply lt_of_mul_lt_mul_right _ (add_pos hp gp).le
      linarith only [mul_lt_mul_of_pos_right c hh,mul_lt_mul_of_pos_right b hp]
    apply lt_of_mul_lt_mul_right _ (mul_pos dp hh).le
    linarith only [mul_lt_mul_of_pos_right h₂ hf,
      mul_pos ha (mul_pos (sub_pos.mpr hd) ep)]

end SPR.N9.NearLine
end
