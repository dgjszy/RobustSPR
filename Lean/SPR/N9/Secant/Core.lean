import SPR.N9.Secant.Pair

/-!
# A two-point identity replaces the power series and its tangent
-/

namespace SPR.N9.Secant

noncomputable section

namespace Low

variable (L : Low) {x y : ℝ}

def lin := L.r + L.s - L.c + L.P
def quad := L.P * L.r + (L.s - L.c) * (L.P - L.c + L.r)
def cubic := (L.c - L.r) * (L.s - L.c) * (L.P - L.c)

theorem qp : 0 < L.quad :=
  add_pos (mul_pos (L.c0.trans L.cp) L.rp)
    (mul_pos (sub_pos.mpr L.cs) (add_pos (sub_pos.mpr L.cp) L.rp))

theorem kp : 0 < L.cubic :=
  mul_pos (mul_pos (sub_pos.mpr L.rc) (sub_pos.mpr L.cs)) (sub_pos.mpr L.cp)

theorem core_mul (hx : 0 < x) (hu : x ≤ 1) :
    L.core x * (1 - L.c * x) =
      (1 - L.lin * x + L.quad * x ^ 2) * (1 - L.c * x) + L.cubic * x ^ 3 := by
  rw [core,A,pair,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr (prod hx hu L.ci)).ne']
  unfold lin quad cubic
  ring

def tilt (x y : ℝ) := (x + y - L.c * x * y) / ((1 - L.c * x) * (1 - L.c * y))

theorem core_cut (hx : 0 < x) (h : x < y) (hu : y ≤ 1) :
    1 - cut x y (L.core x) (L.core y) = x * y * (L.quad + L.cubic * L.tilt x y) := by
  have U := L.core_mul hx (h.le.trans hu)
  have V := L.core_mul (hx.trans h) hu
  have hd := mul_pos (sub_pos.mpr (prod hx (h.le.trans hu) L.ci))
    (sub_pos.mpr (prod (hx.trans h) hu L.ci))
  have ht := sub_pos.mpr h
  apply mul_right_cancel₀ hd.ne'
  rw [mul_assoc (x * y),add_mul,mul_assoc L.cubic,tilt,div_mul_cancel₀ _ hd.ne']
  apply mul_right_cancel₀ ht.ne'
  rw [mul_right_comm (1-_) _ (y - x),sub_mul,one_mul,cut,div_mul_cancel₀ _ ht.ne']
  linear_combination -y * (1 - L.c * y) * U + x * (1 - L.c * x) * V

theorem split_tilt (hx : 0 < x) (hy : 0 < y) (hu : x ≤ 1) (hv : y ≤ 1) :
    L.tilt x y = x / (1 - L.c * x)+ y / ((1 - L.c * x) * (1 - L.c * y)) := by
  have ha := sub_pos.mpr (prod hx hu L.ci)
  have hb := sub_pos.mpr (prod hy hv L.ci)
  rw [tilt,div_eq_iff (mul_pos ha hb).ne',add_mul,← mul_assoc,
    div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ (mul_pos ha hb).ne']
  ring

end Low
end
end SPR.N9.Secant

