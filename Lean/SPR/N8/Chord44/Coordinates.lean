import SPR.N8.Chord.Layout

/-!
# Signed and absolute chord coordinates

For every position outside (a,b) the two coordinates agree. The two
inside positions enter only in the first ratio comparison.
-/

namespace SPR.N8.Chord44

/-- The physical locations are read in the forward direction here. -/
structure Layout extends toBands : SPR.N8.Back.Layout where
  obstruction : (b-r)*(s-b) ≤ (a-r)*(s-a)

namespace Layout

noncomputable section

variable (V : Layout)

def dist := Chord.dist V.a V.b

theorem near {t : ℝ} (ht : t < V.a) : V.dist t = (V.b - t) / (V.a - t) := by
  rw [dist,Chord.dist,abs_of_pos (sub_pos.mpr ht),abs_of_pos (sub_pos.mpr (ht.trans V.ab))]

theorem far {t : ℝ} (ht : V.b < t) : V.dist t = (t - V.b) / (t - V.a) := by
  rw [dist,Chord.dist,abs_sub_comm V.b,abs_sub_comm V.a,
    abs_of_pos (sub_pos.mpr ht),abs_of_pos (sub_pos.mpr (V.ab.trans ht))]

theorem outside {t : ℝ} (ht : t < V.a ∨ V.b < t) :
    V.b - t = (V.a - t) * V.dist t := by
  rcases ht with h | h
  · rw [V.near h,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  · rw [V.far h,← neg_sub t V.a,neg_mul,mul_div_cancel₀ _
      (sub_pos.mpr (V.ab.trans h)).ne',neg_sub]

theorem near_lt {u v : ℝ} (h : u < v) (hv : v < V.a) : V.dist u < V.dist v := by
  rw [V.near hv,V.near (h.trans hv),
    div_lt_div_iff₀ (sub_pos.mpr (h.trans hv)) (sub_pos.mpr hv)]
  linarith only [mul_pos (sub_pos.mpr V.ab) (sub_pos.mpr h)]

theorem far_lt {u v : ℝ} (hu : V.b < u) (h : u < v) : V.dist u < V.dist v := by
  rw [V.far hu,V.far (hu.trans h),
    div_lt_div_iff₀ (sub_pos.mpr (V.ab.trans hu)) (sub_pos.mpr (V.ab.trans (hu.trans h)))]
  linarith only [mul_pos (sub_pos.mpr V.ab) (sub_pos.mpr h)]

theorem small {v : ℝ} (h : V.b < v) : V.dist v < 1 := by
  rw [V.far h,div_lt_one (sub_pos.mpr (V.ab.trans h))]
  linarith only [V.ab]

theorem pos_far {v : ℝ} (h : V.b < v) : 0 < V.dist v := by
  rw [V.far h]
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr (V.ab.trans h))

/-- The scale at zero. -/
def A (_V : Layout) : ℝ := 1
def T := V.dist V.τ
def B := V.dist V.r
def S := V.dist V.s
def H := V.dist V.h
def L := V.dist V.l
def I := V.dist V.i
def X := V.dist V.x
def K := V.dist V.k
def Y := V.dist V.z
def G := V.dist V.γ

theorem A_eq : V.A = 1 := rfl
theorem oneA : 1 ≤ V.A := le_rfl
theorem AT : V.A < V.T := by
  rw [A_eq,T,V.near (V.head.trans V.ra)]
  exact (one_lt_div (sub_pos.mpr (V.head.trans V.ra))).mpr (sub_lt_sub_right V.ab _)
theorem TB : V.T < V.B := V.near_lt V.head V.ra
theorem Sp : 0 < V.S := V.pos_far V.bs
theorem SX : V.S < V.X := V.far_lt V.bs (V.sd.trans V.dx)
theorem Ip : 0 < V.I := V.pos_far V.bi
theorem IX : V.I < V.X := V.far_lt V.bi V.ix
theorem XK : V.X < V.K := V.far_lt V.bx V.xk
theorem KY : V.K < V.Y := V.far_lt (V.bx.trans V.xk) V.kz
theorem KG : V.K < V.G := V.far_lt (V.bx.trans V.xk) V.kg
theorem XH : V.X < V.H := V.far_lt V.bx V.xh
theorem YL : V.Y < V.L := V.far_lt (V.bx.trans V.xz) V.zl
theorem HL : V.H < V.L := V.far_lt (V.bx.trans V.xh) (V.hj.trans V.jl)
theorem L1 : V.L < 1 := V.small (V.bx.trans (V.xz.trans V.zl))
theorem G1 : V.G < 1 := V.small V.bg

theorem YH (h : V.switched = false) : V.Y < V.H :=
  V.far_lt (V.bx.trans V.xz) (V.zz h)
theorem HY (h : V.switched = true) : V.H < V.Y :=
  V.far_lt (V.bx.trans V.xh) (V.zn h).2.1

theorem GY (h : V.switched = true) : V.G < V.Y :=
  V.far_lt V.bg (V.gn.trans (V.zn h).1)

theorem Ap : 0 < V.A := zero_lt_one.trans_le V.oneA
theorem Tp : 0 < V.T := V.Ap.trans V.AT
theorem Bp : 0 < V.B := V.Tp.trans V.TB
theorem Xp : 0 < V.X := V.Ip.trans V.IX
theorem Kp : 0 < V.K := V.Xp.trans V.XK
theorem Yp : 0 < V.Y := V.Kp.trans V.KY
theorem Gp : 0 < V.G := V.Kp.trans V.KG
theorem Hp : 0 < V.H := V.Xp.trans V.XH
theorem Lp : 0 < V.L := V.Hp.trans V.HL
theorem Y1 : V.Y < 1 := V.YL.trans V.L1
theorem X1 : V.X < 1 := V.XH.trans (V.HL.trans V.L1)

end
end Layout
end SPR.N8.Chord44
