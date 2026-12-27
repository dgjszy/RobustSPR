import SPR.N9.Pencil.Outer

/-!
# Both inside rows keep the same high-root coefficient
-/

namespace SPR.N9.Pencil

noncomputable section

open Split

namespace Move

variable (M : Move) {x y : ℝ}

def term (x : ℝ) := 1 - M.S.χ * M.hat x / M.hat 1

theorem term_pos (hx : 0 < x) (hu : x < 1) : 0 < M.term x := by
  rw [term,sub_pos,div_lt_one M.hi]
  exact lt_trans (mul_lt_of_lt_one_left (M.hp hx hu.le) M.S.χu) (M.mono hu le_rfl)

theorem cost_B :
    M.cost M.b * (M.hat M.b * (M.hat 1 - M.hat M.b) / (M.hat M.π - M.hat M.b)
      * M.term M.b) ≤ M.B := by
  have hg := M.S.gain
  have h₁ := sub_pos.mpr M.br
  have h₂ := sub_pos.mpr M.bx
  have he := M.br.trans M.re
  have ht := M.term_pos M.bp M.bi
  have hm := M.mp (x := 1) le_rfl
  have hh : M.cost M.b * (M.hat M.b * (M.hat 1 - M.hat M.b) /
      (M.hat M.π - M.hat M.b) * M.term M.b) =
      M.b * (1-M.b) * M.term M.b / (M.S.p*(M.π-M.b)) * (M.m M.ξ / M.m M.ρ) := by
    rw [M.diff M.bi.le le_rfl,M.diff M.bi.le M.S.L.lt.le,hat,cost,M.price]
    field_simp [M.mb.ne',M.mx.ne',M.ma.ne',M.mr.ne']
  rw [hh,Frame.B]
  have hp := mul_pos M.bp (sub_pos.mpr M.bi)
  refine (mul_le_of_le_one_right (div_pos (mul_pos hp ht) (mul_pos hg h₂)).le
    ((div_le_one M.mr).mpr (M.low_mono (M.re.trans M.ex).le))).trans ?_
  have h := mul_le_mul (sub_le_sub_right M.re.le M.b) (M.loss M.bp M.bi) ht.le
    (sub_nonneg.mpr he.le)
  have hf := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hp.le)
    (mul_pos (mul_pos hg h₁) h₂).le
  rw [show M.b * (1 - M.b) * M.term M.b / (M.S.p * (M.π-M.b)) =
    M.b * (1 - M.b) * ((M.ρ-M.b)*M.term M.b) / (M.S.p*(M.ρ-M.b)*(M.π-M.b))
      by field_simp]
  rw [mul_assoc (M.b * (1-M.b)) (M.η-M.b)]
  exact hf

theorem moved_le {x y : ℝ} (hxy : x ≤ y) :
    (M.u - y) * M.m x ≤ (M.u - x) * M.m y := by
  unfold m
  have h := mul_le_of_le_one_left M.nonneg M.ui.le
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (h.trans M.lt.le))]

theorem cost_U :
    M.cost M.u * (M.hat M.u * (M.hat 1 - M.hat M.u) / (M.hat M.u - M.hat M.b)
      * M.term M.u) ≤ M.U := by
  have h₁ := sub_pos.mpr M.bu
  have h₂ := sub_pos.mpr M.pu
  have h₃ := sub_pos.mpr (M.S.L.rs.trans M.pu)
  have h₄ := sub_pos.mpr (M.xp.trans M.pu)
  have ht := M.term_pos M.up M.ui
  have hm := M.mp (x := 1) le_rfl
  have he : M.cost M.u * (M.hat M.u * (M.hat 1 - M.hat M.u) /
      (M.hat M.u - M.hat M.b) * M.term M.u) =
      (M.u*(1-M.u)/(M.S.p*(M.u-M.ρ)*(M.u-M.π))) *
      (M.term M.u*((M.u-M.ρ)*M.m M.b)*(M.u-M.π)*M.m M.ξ /
        ((M.u-M.b)*M.m M.ρ*M.m M.π)) := by
    rw [M.diff M.ui.le le_rfl,M.diff M.bi.le M.ui.le,hat,cost,M.price]
    field_simp [M.mu.ne',M.mb.ne',M.mx.ne',M.ma.ne',M.mr.ne',M.S.gain.ne']
  rw [he,Frame.U]
  rw [show M.u*(1-M.u)*(M.u-M.ξ)*M.eps M.u/(M.S.p*(M.u-M.ρ)*(M.u-M.π)) =
      (M.u*(1-M.u)/(M.S.p*(M.u-M.ρ)*(M.u-M.π)))*(M.eps M.u*(M.u-M.ξ)) by ring]
  apply mul_le_mul_of_nonneg_left _ (div_pos (mul_pos M.up (sub_pos.mpr M.ui))
    (mul_pos (mul_pos M.S.gain h₃) h₂)).le
  rw [div_le_iff₀ (mul_pos (mul_pos h₁ M.mr) M.mx)]
  have hh := mul_le_mul (M.moved_le M.br.le) (M.moved_le M.xp.le)
    (mul_pos h₂ M.miξ).le (mul_pos h₁ M.mr).le
  have hh' := mul_le_mul (M.loss M.up M.ui) hh
    (mul_pos (mul_pos h₃ M.mb) (mul_pos h₂ M.miξ)).le (ht.le.trans (M.loss M.up M.ui))
  unfold term Frame.ρ Frame.π
  linarith only [hh']

end Move
end
end SPR.N9.Pencil

