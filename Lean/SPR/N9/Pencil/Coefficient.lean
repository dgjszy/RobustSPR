import SPR.N9.Pencil.Frame

/-!
# The high-root loss and the common shifted ratio
-/

namespace SPR.N9.Pencil

noncomputable section

open Split

namespace Move

variable (M : Move) {x y : ℝ}

theorem hi : 0 < M.hat 1 := M.hp one_pos le_rfl
theorem ma : 0 < M.m M.α := M.mp M.S.L.small.le
theorem mr : 0 < M.m M.ρ := M.mp (M.S.L.rs.trans M.S.L.lt).le
theorem mx : 0 < M.m M.π := M.mp M.S.L.lt.le
theorem mb : 0 < M.m M.b := M.mp M.bi.le
theorem mu : 0 < M.m M.u := M.mp M.ui.le
theorem mv : 0 < M.m M.v := M.mp M.last.le
theorem me : 0 < M.m M.η := M.mp (M.ex.trans (M.xp.trans M.S.L.lt)).le
theorem miξ : 0 < M.m M.ξ := M.mp (M.xp.trans M.S.L.lt).le

theorem ratio : M.p * M.hat M.π / M.hat 1 * M.hat M.ρ = M.hat M.α := by
  rw [M.price,hat,hat,hat,hat]
  have hm := M.mp (x := 1) le_rfl
  field_simp [M.mx.ne',M.mr.ne',M.ma.ne',hm.ne']
  linarith only [M.rel]

theorem cap_b :
    M.p * M.hat M.π / M.hat 1 * M.hat M.b < M.hat M.α := by
  rw [← M.ratio]
  exact mul_lt_mul_of_pos_left (M.mono M.br (M.S.L.rs.trans M.S.L.lt).le)
    (div_pos (mul_pos M.p0 (M.hp M.S.L.sp M.S.L.lt.le)) M.hi)

theorem cap_a :
    M.p * M.hat M.π / M.hat 1 * M.hat M.b < M.hat M.a :=
  M.cap_b.trans (M.mono M.aa (M.ab.trans M.bi).le)

theorem bonus :
    (1 - M.S.χ * M.hat M.π / M.hat 1) / 2 = M.S.bonus M.t := by
  rw [hat,hat,M.mi,Scale.bonus,one_div,div_inv_eq_mul,m]
  ring

theorem low_mono (h : x ≤ y) : M.m y ≤ M.m x :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right h M.nonneg) _

theorem loss (hx : 0 < x) (hu : x < 1) :
    1 - M.S.χ * M.hat x / M.hat 1 ≤ M.eps x := by
  have h₁ : 0 < 1 - M.S.x*x :=
    sub_pos.mpr ((mul_lt_of_lt_one_right M.S.pos hu).trans M.S.lt)
  have h₂ : 0 < 1 - M.S.y*x :=
    sub_pos.mpr ((mul_lt_of_lt_one_right M.S.yp hu).trans M.S.yu)
  have h₃ : 0 < 1 - M.S.z*x :=
    sub_pos.mpr ((mul_lt_of_lt_one_right M.S.zz hu).trans M.S.zu)
  have h₄ : M.S.w < M.S.z := mul_lt_mul_of_pos_left M.S.H.ar M.S.pos
  have h₅ : 0 < 1 - M.S.y := sub_pos.mpr M.S.yu
  have h₆ := M.mp hu.le
  have h₇ := sub_pos.mpr M.lt
  apply le_trans (b := (1-M.S.x*x)/(1-M.S.y*x))
  · rw [hat,hat,M.mi]
    have he : (1-M.S.x*x)/(1-M.S.y*x) =
        1 - M.S.χ * (x/(1-M.S.y*x)) / (1/(1-M.S.y)) := by
      unfold Scale.χ
      rw [one_div,div_inv_eq_mul]
      have h₂' : 0 < 1 - x*M.S.y := by rwa [mul_comm]
      field_simp
      ring
    rw [he]
    apply sub_le_sub_left
    rw [one_div,one_div,div_inv_eq_mul,div_inv_eq_mul]
    have hh := mul_nonneg (sub_nonneg.mpr M.cap) (sub_nonneg.mpr hu.le)
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ M.S.χp.le
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ h₂ h₆]
    unfold m
    linarith only [mul_nonneg hx.le hh]
  unfold Frame.eps
  rw [div_le_div_iff₀ h₂ (mul_pos h₂ h₃)]
  exact le_of_lt (by
    linarith only [mul_pos (mul_pos h₁ h₂) (mul_pos (sub_pos.mpr h₄) hx)])

end Move
end
end SPR.N9.Pencil

