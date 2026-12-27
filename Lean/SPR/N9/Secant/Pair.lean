import SPR.N9.Secant.Intercept

/-!
# Dropping the first true root improves the intercept in a strict direction
-/

namespace SPR.N9.Secant

noncomputable section

/-- All roots use the lower true even second root as unit.
The first four low roots need not be compared across axes here. -/
structure Low where
  r : ℝ
  c : ℝ
  s : ℝ
  R : ℝ
  H : ℝ
  P : ℝ
  rp : 0 < r
  rc : r < c
  cs : c < s
  si : s < 1
  RH : R < H
  HP : H < P
  cp : c < P
  ps : P < s

namespace Low
variable (L : Low) {x y : ℝ}

abbrev A := pair L.r L.s L.c
abbrev B := pair L.R L.P L.H
def full (t : ℝ) := L.A t * L.B t
def core (t : ℝ) := (1 - L.P * t) * L.A t

theorem c0 : 0 < L.c := L.rp.trans L.rc
theorem ci : L.c < 1 := L.cs.trans L.si
theorem pi : L.P < 1 := L.ps.trans L.si
theorem hi : L.H < 1 := L.HP.trans L.pi
theorem ri : L.r < 1 := L.rc.trans L.ci

theorem prod (hx : 0 < x) (hu : x ≤ 1) {j : ℝ} (hj : j < 1) : j * x < 1 :=
  (mul_lt_of_lt_one_left hx hj).trans_le hu

theorem pos (hx : 0 < x) (hu : x ≤ 1) : 0 < L.A x :=
  div_pos (mul_pos (sub_pos.mpr (prod hx hu L.ri)) (sub_pos.mpr (prod hx hu L.si)))
    (sub_pos.mpr (prod hx hu L.ci))

theorem anti (hx : 0 < x) (h : x < y) (hu : y ≤ 1) : L.A y < L.A x := by
  have hy := hx.trans h
  have h₁ := prod hx (h.le.trans hu) L.ci
  have h₂ := prod hy hu L.ci
  have he := ratio h h₁ h₂ L.cs
  have hr := sub_lt_sub_left (mul_lt_mul_of_pos_left h L.rp) 1
  unfold A pair
  rw [mul_div_assoc,mul_div_assoc]
  apply (mul_lt_mul_of_pos_right hr
    (div_pos (sub_pos.mpr (prod hy hu L.si)) (sub_pos.mpr h₂))).trans
  exact mul_lt_mul_of_pos_left he (sub_pos.mpr (prod hx (h.le.trans hu) L.ri))

def diff (x : ℝ) := L.A x * ((1 - L.P * x) / (1 - L.H * x))

theorem expansion (hx : 0 < x) (hu : x ≤ 1) :
    L.full x = L.core x + (L.H - L.R) * x * L.diff x := by
  rw [full,B,split _ _ (prod hx hu L.hi),core,diff]
  ring

theorem improve (hx : 0 < x) (h : x < y) (hu : y ≤ 1) :
    cut x y (L.core x) (L.core y) < cut x y (L.full x) (L.full y) := by
  have hy := hx.trans h
  have ht := h.le.trans hu
  have hk := prod hy hu L.hi
  rw [L.expansion hx ht,L.expansion hy hu]
  apply cancellation hx h (sub_pos.mpr L.RH)
  apply lt_trans (mul_lt_mul_of_pos_right (L.anti hx h hu)
    (div_pos (sub_pos.mpr (prod hy hu L.pi)) (sub_pos.mpr hk)))
  exact mul_lt_mul_of_pos_left (ratio h (prod hx ht L.hi) hk L.HP) (L.pos hx ht)

end Low
end
end SPR.N9.Secant

