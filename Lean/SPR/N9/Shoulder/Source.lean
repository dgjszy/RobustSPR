import SPR.N9.Shoulder.Reach

/-!
# Readings at a translated true first root, one late contact and a terminal root
-/

namespace SPR.N9.Shoulder

noncomputable section


/-- All distances in this statement use the same origin. -/
structure Source where
  x : ℝ
  u : ℝ
  v : ℝ
  h : ℝ
  G : ℝ
  N : ℝ
  ξ : ℝ
  β : ℝ
  δ : ℝ
  C : ℝ
  w : ℝ
  X : ℝ
  Y : ℝ
  dp : 0 < δ
  dξ : δ < ξ
  ξu : ξ < u
  uβ : u < β
  βv : β < v
  vx : v < x
  xh : x < h
  hG : h < G
  GN : G < N
  cp : 0 < C
  first : w ≤ C * δ * (ξ - δ) * (β - δ) * (N - δ)
  read : C * x * (x - ξ) * (x - β) * (N - x) < X
  last : Y = C * G * (G - ξ) * (G - β) * (N - G)
  start : w ≤ X
  finish : X ≤ Y
  chord : G * X ≤ (G - x) * w + x * Y

namespace Source

variable (R : Source)

abbrev f := R.x - R.u
abbrev g := R.x - R.v
abbrev a := 1 / R.g
abbrev b := 1 / R.f
abbrev c := 1 / length R.f R.g
abbrev s := R.G - R.x

theorem uv : R.u < R.v := R.uβ.trans R.βv
theorem du : R.δ < R.u := R.dξ.trans R.ξu
theorem xb : R.β < R.x := R.βv.trans R.vx
theorem xe : R.ξ < R.x := R.ξu.trans (R.uv.trans R.vx)
theorem xp : 0 < R.x := R.dp.trans (R.dξ.trans R.xe)
theorem xG : R.x < R.G := R.xh.trans R.hG
theorem xN : R.x < R.N := R.xG.trans R.GN
theorem sp : 0 < R.s := sub_pos.mpr R.xG
theorem gp : 0 < R.g := sub_pos.mpr R.vx
theorem gf : R.g < R.f := sub_lt_sub_left R.uv _
theorem fx : R.f < R.x := sub_lt_self _ (R.dp.trans R.du)
theorem fp : 0 < R.f := R.gp.trans R.gf
theorem lp : 0 < length R.f R.g := add_pos R.fp (by have := R.gp; positivity)
theorem ap : 0 < R.a := one_div_pos.mpr R.gp
theorem bp : 0 < R.b := one_div_pos.mpr R.fp
theorem kp : 0 < R.c := one_div_pos.mpr R.lp

def scale := R.C * (R.x - R.ξ) * (R.x - R.β)

theorem scale_pos : 0 < R.scale :=
  mul_pos (mul_pos R.cp (sub_pos.mpr R.xe)) (sub_pos.mpr R.xb)

theorem cost : R.scale * R.x * (R.N - R.x) < R.X := by
  unfold scale
  linarith only [R.read]

theorem positive : 0 < R.X :=
  (mul_pos (mul_pos R.scale_pos R.xp) (sub_pos.mpr R.xN)).trans R.cost

theorem line {d y : ℝ} (hd : 0 < d) (he : d ≤ R.x - y) :
    R.G - y ≤ (R.x - y) * (1 + (1 / d) * R.s) := by
  have hh := mul_le_mul_of_nonneg_right he R.sp.le
  unfold s at *
  field_simp
  linarith only [hh]

theorem growth :
    R.Y ≤ R.scale * R.G * (1 + R.a * R.s) * (1 + R.b * R.s) * (R.N - R.G) := by
  have he := R.line R.fp (sub_le_sub_left R.ξu.le R.x)
  have hb := R.line R.gp (sub_le_sub_left R.βv.le R.x)
  have hp := R.xp.trans R.xG
  have hh := R.xe.trans R.xG
  have hy : 0 < (R.x - R.ξ) * (1 + R.b * R.s) := (sub_pos.mpr hh).trans_le he
  have hi := R.xb.trans R.xG
  have ht := R.GN
  have hc := R.cp
  rw [R.last]
  unfold scale
  calc
    _ ≤ R.C * R.G * ((R.x - R.ξ) * (1 + R.b * R.s)) *
        ((R.x - R.β) * (1 + R.a * R.s)) * (R.N - R.G) := by
      gcongr
    _ = _ := by ring

theorem bound {k : ℝ} (hk : R.G * R.X ≤ R.x * R.Y * (1 + k * R.s)) (kp : 0 < k) :
    R.N - R.x < power R.a R.b k R.s * (R.N - R.x - R.s) := by
  have hp := R.xp
  have hs := R.sp
  have hh := R.xp.trans R.xG
  have ht := (mul_lt_mul_of_pos_left R.cost hh).trans_le hk
  have hl := ht.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left R.growth hp.le) (by positivity))
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos R.scale_pos hp) hh).le
  rw [show R.N - R.x - R.s=R.N - R.G by unfold s; ring]
  unfold power
  linarith only [hl]

end Source
end
end SPR.N9.Shoulder

