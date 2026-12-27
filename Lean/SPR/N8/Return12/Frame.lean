import SPR.N8.RateTables12.Cover

/-!
# Scalar estimates at η in units of k minus η
-/

namespace SPR.N8.Return12

noncomputable section

/-- Late data measured from η. The first lower odd root has coordinate
zero and the second has coordinate one. -/
structure Frame where
  ξ : ℝ
  i : ℝ
  v : ℝ
  h : ℝ
  n : ℝ
  δ : ℝ
  q : ℝ
  τ : ℝ
  P : ℝ

namespace Frame

variable (R : Frame)
def e := R.ξ / R.i
def r := 1 - R.ξ
def z := R.n - 1
def Z := R.z / R.r
def b := R.r / R.i
def s := 1 / R.δ
def T := (R.q - R.n) / (R.q - R.v)
def t := (R.v - R.i) / (1 - R.v)
def σ := R.n * R.s
def D := (1 - R.v * R.s) * (R.n - R.ξ)
def K := R.D / (R.z * R.T)
def U := R.v * (1 - R.i) * R.r / (R.i * (1 - R.v))
def cost := R.n / (R.r * (R.n - R.ξ))
def a := (1 + R.e + 3 * R.cost) / 4

/-- Price threshold corresponding to a chart of the finite comparison. -/
def target (p : Bool) := if p then (3:ℝ) / 2 else 1 + R.e * R.Z / 2

def loss (P : ℝ) :=
  R.a * (R.n - R.v) * R.D + R.U * R.n * (1 - R.s) * (R.D - (1 - R.v) * R.T)-
    P * (1 - R.v * R.T * R.s) * (R.n * R.D + R.v * R.z * R.T)

end Frame

/-- The two strict inequalities are read at the same h, v and price P. -/
structure Valid (R : Frame) : Prop where
  ξp : 0 < R.ξ
  ξi : R.ξ < R.i
  iv : R.i < R.v
  v1 : R.v < 1
  h1 : 1 < R.h
  hn : R.h < R.n
  nδ : R.n < R.δ
  δq : R.δ < R.q
  τ₁ : 1 + R.e < R.τ
  τ₂ : R.cost < R.τ
  broad : 1 + R.e / (1 + R.Z) ≤ R.b
  basic : R.τ * (1 - R.ξ / R.h) < R.P
  position : R.K * (R.n - R.h) < R.h - R.v
  amount : R.τ * (R.h - R.v) + R.U * R.n / R.z * (1 - R.s) * (R.h - 1) <
    R.P * R.h * (1 - R.v * R.s * R.T)

namespace Valid

variable {R : Frame} (H : Valid R)
include H
theorem ip : 0 < R.i := H.ξp.trans H.ξi
theorem vp : 0 < R.v := H.ip.trans H.iv
theorem hp : 0 < R.h := one_pos.trans H.h1
theorem np : 0 < R.n := H.hp.trans H.hn
theorem δp : 0 < R.δ := H.np.trans H.nδ
theorem qp : 0 < R.q := H.δp.trans H.δq
theorem i1 : R.i < 1 := H.iv.trans H.v1
theorem ξ1 : R.ξ < 1 := H.ξi.trans H.i1
theorem n1 : 1 < R.n := H.h1.trans H.hn
theorem vn : R.v < R.n := H.v1.trans H.n1
theorem vh : R.v < R.h := H.v1.trans H.h1
theorem ξn : R.ξ < R.n := H.ξ1.trans H.n1
theorem nq : R.n < R.q := H.nδ.trans H.δq
theorem ep : 0 < R.e := div_pos H.ξp H.ip
theorem e1 : R.e < 1 := (div_lt_one H.ip).mpr H.ξi
theorem rp : 0 < R.r := sub_pos.mpr H.ξ1
theorem zp : 0 < R.z := sub_pos.mpr H.n1
theorem Zp : 0 < R.Z := div_pos H.zp H.rp
theorem bp : 0 < R.b := div_pos H.rp H.ip
theorem sp : 0 < R.s := one_div_pos.mpr H.δp
theorem s1 : R.s < 1 := (div_lt_one H.δp).mpr (H.n1.trans H.nδ)
theorem Tp : 0 < R.T := div_pos (sub_pos.mpr H.nq) (sub_pos.mpr (H.vn.trans H.nq))
theorem T1 : R.T < 1 :=
  (div_lt_one (sub_pos.mpr (H.vn.trans H.nq))).mpr (sub_lt_sub_left H.vn _)
theorem tp : 0 < R.t := div_pos (sub_pos.mpr H.iv) (sub_pos.mpr H.v1)
theorem σp : 0 < R.σ := mul_pos H.np H.sp
theorem σ1 : R.σ < 1 := by
  rw [Frame.σ, Frame.s, mul_one_div, div_lt_one H.δp]
  exact H.nδ
theorem vs : R.v * R.s < 1 :=
  (mul_lt_of_lt_one_left H.sp H.v1).trans H.s1
theorem Dp : 0 < R.D := mul_pos (sub_pos.mpr H.vs) (sub_pos.mpr H.ξn)
theorem Kp : 0 < R.K := div_pos H.Dp (mul_pos H.zp H.Tp)
theorem Up : 0 < R.U :=
  div_pos (mul_pos (mul_pos H.vp (sub_pos.mpr H.i1)) H.rp)
    (mul_pos H.ip (sub_pos.mpr H.v1))
theorem cp : 0 < R.cost := div_pos H.np (mul_pos H.rp (sub_pos.mpr H.ξn))
theorem τp : 0 < R.τ := H.cp.trans H.τ₂
theorem ap : 0 < R.a := div_pos (add_pos (add_pos one_pos H.ep)
    (mul_pos (by norm_num) H.cp)) (by norm_num)

end Valid

end
end SPR.N8.Return12
