import SPR.N9.Pencil.Coefficient

/-!
# The two outside rows directly in physical low-root coordinates
-/

namespace SPR.N9.Pencil

noncomputable section

open Split

namespace Move

variable (M : Move) {x y : ℝ}

def cost (x : ℝ) := M.m x * M.m M.ξ / (M.p * M.m M.α)

theorem cost_pos (hx : x ≤ 1) : 0 < M.cost x :=
  div_pos (mul_pos (M.mp hx) M.miξ) (mul_pos M.p0 M.ma)

theorem mi_a : M.a < 1 := M.ab.trans M.bi
theorem mi_ξ : M.ξ < 1 := M.xp.trans M.S.L.lt

theorem cost_A :
    M.cost M.a * (M.p * (M.hat M.b - M.hat M.a) * M.hat M.a /
      (M.hat M.a - M.p * M.hat M.π / M.hat 1 * M.hat M.b)) ≤ M.A := by
  have hm := M.mp M.mi_a.le
  have h₁ := M.mono M.aa M.mi_a.le
  have h₂ := M.mono M.ab M.bi.le
  have hp := mul_pos (mul_pos M.p0 (sub_pos.mpr h₂)) (M.hp M.ap M.mi_a.le)
  have he := div_le_div_of_nonneg_left hp.le (sub_pos.mpr h₁)
    (sub_le_sub_left M.cap_b.le (M.hat M.a))
  apply (mul_le_mul_of_nonneg_left he (M.cost_pos M.mi_a.le).le).trans
  have hb := M.br.trans M.re
  have hξ := M.low_mono (hb.trans M.ex).le
  have h₃ := sub_pos.mpr M.aa
  have hu : M.cost M.a * (M.p * (M.hat M.b - M.hat M.a) * M.hat M.a /
      (M.hat M.a - M.hat M.α)) = M.a * (M.b-M.a)/(M.a-M.α) * (M.m M.ξ/M.m M.b) := by
    rw [M.diff M.mi_a.le M.bi.le,M.diff M.S.L.small.le M.mi_a.le,hat,cost]
    field_simp [M.ma.ne',M.mb.ne',M.p0.ne']
  rw [hu,Frame.A]
  refine (mul_le_of_le_one_right (div_pos (mul_pos M.ap (sub_pos.mpr M.ab)) h₃).le
    ((div_le_one M.mb).mpr hξ)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hb.le _) M.ap.le) h₃.le

theorem cost_V : M.cost M.v * (M.p * (M.hat M.v - M.hat M.π)) ≤ M.V := by
  have hv := M.pu.trans M.uv
  have ha := M.aa.trans (M.ab.trans (M.bu.trans M.uv))
  have hx := M.xp.trans hv
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr ha
  have h₃ := M.up.trans M.uv
  have he : M.cost M.v * (M.p * (M.hat M.v - M.hat M.ξ)) =
      (M.v-M.ξ) / M.m M.α := by
    rw [M.diff M.mi_ξ.le M.last.le,cost]
    field_simp [M.mv.ne',M.miξ.ne',M.ma.ne',M.p0.ne']
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (M.mono M.xp M.S.L.lt.le).le (M.hat M.v)) M.p0.le)
    (M.cost_pos M.last.le).le
  apply hh.trans
  rw [he,Frame.V,div_le_div_iff₀ M.ma h₂]
  have hw := mul_le_of_le_one_left M.nonneg M.last.le
  have hr : M.v - M.α ≤ M.v * M.m M.α := by
    unfold m
    linarith only [mul_le_of_le_one_right M.S.L.nonneg (hw.trans M.lt.le)]
  linarith only [mul_le_mul_of_nonneg_left hr h₁.le]

end Move
end
end SPR.N9.Pencil

