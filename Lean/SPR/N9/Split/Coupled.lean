import SPR.N9.Split.Price

/-!
# Two actual widths bound a common distance without a square root
-/

namespace SPR.N9.Split

noncomputable section

/-- Couple the original even axis T with the true reciprocal of the
original odd axis W.S. Only these two cross inequalities are needed. -/
structure Coupled where
  W : Window
  T : Scale
  valid : T.Positive
  zero : T.L.a = 0
  first : W.x < T.x * T.H.s
  second : W.S.x < T.H.s

namespace Coupled

variable (J : Coupled)

abbrev x := J.W.x
abbrev j := J.W.S.x
abbrev V := J.T.p
abbrev β := J.T.x
abbrev R := J.T.L.r
abbrev P := J.T.L.s
abbrev δ := J.T.L.gap

theorem gap : J.δ = 1 - J.R - J.P := by rw [δ,Side.gap,J.zero,add_zero]

theorem dp : 0 < J.δ := J.valid.first.1

theorem rise : 1 + J.β*J.δ < J.V := by
  have hh : J.β * J.δ < J.V - 1 := J.valid.first.2
  linarith only [hh]

theorem left : J.V * J.x < J.β := by
  have h₁ := mul_lt_mul_of_pos_left J.first J.T.gain
  have h₂ := mul_lt_mul_of_pos_left J.valid.reflect.small J.T.pos
  change J.V * J.x < J.V * (J.β * J.T.H.s) at h₁
  change J.β * (J.V * J.T.H.s) < J.β * 1 at h₂
  linarith only [h₁,h₂]

theorem right : J.V * J.j < 1 :=
  (mul_lt_mul_of_pos_left J.second J.T.gain).trans J.valid.reflect.small

theorem cap : J.x * J.δ < 1 - J.j := by
  apply lt_of_mul_lt_mul_left _ J.T.gain.le
  linarith only [mul_lt_mul_of_pos_right J.left J.dp,J.rise,J.right]

theorem raw : J.β * (J.R * J.P) < J.δ * (1 - J.β * (J.R + J.P)) := by
  have h := J.valid.second
  rw [J.zero,sub_zero] at h
  exact h

theorem product : J.x * (J.R * J.P) < J.δ * (1-J.x) := by
  have h₁ : J.x * (1 - J.β * (J.R + J.P)) < J.β * (1-J.x) := by
    have hr := mul_lt_mul_of_pos_right J.rise J.W.xp
    change (1 + J.β * J.δ) * J.x < J.V * J.x at hr
    rw [J.gap] at hr
    linarith only [hr,J.left]
  apply lt_of_mul_lt_mul_left _ J.T.pos.le
  linarith only [mul_lt_mul_of_pos_left J.raw J.W.xp,mul_lt_mul_of_pos_left h₁ J.dp]

theorem b_square : (J.x * J.R / (1-J.x))^2 < J.x * J.δ / (1-J.x) := by
  have h₁ := mul_lt_mul_of_pos_left J.T.L.rs J.T.L.rp
  have h₂ := (mul_lt_mul_of_pos_left h₁ J.W.xp).trans J.product
  have hg := J.W.g
  rw [div_pow,sq (1-J.x),div_lt_div_iff₀ (mul_pos hg hg) hg]
  have hw : 0 < J.x * (1-J.x) := mul_pos J.W.xp hg
  change J.x * (J.R * J.R) < J.δ * (1-J.x) at h₂
  linarith only [mul_lt_mul_of_pos_right h₂ hw]

theorem qcap : J.W.q (J.x * J.P) < 2 - 3 * J.W.c / 2 := by
  let b := J.x * J.R / (1-J.x)
  let a := J.x * J.δ / (1-J.x)
  have hb : b^2 < a := J.b_square
  have ha : a < 1 - J.W.c := by
    rw [Window.c,show 1 - (J.j-J.x)/(1-J.x) = (1-J.j)/(1-J.x) by
      have hg : 1-J.x ≠ 0 := J.W.g.ne'
      field_simp; ring]
    exact div_lt_div_of_pos_right J.cap J.W.g
  have he : J.W.q (J.x * J.P) = a + b := by
    unfold Window.q a b
    rw [← add_div,J.gap]
    change (J.x-J.x*J.P) / (1-J.x) = _
    ring
  linarith only [ha,hb,he,sq_nonneg (1-b)]

end Coupled
end
end SPR.N9.Split

