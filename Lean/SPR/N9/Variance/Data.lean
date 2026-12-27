import SPR.N9.Variance.Chart
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Ordered nodes for the four-point price

The outer scale is one and the last node has already been moved to that
endpoint. The parameter `z` will be interpolated from its two endpoint values.
The fields of `Data` retain the actual positions and the original factor `p`.
-/

namespace SPR.N9.Variance

noncomputable section

/-- Low nodes `a,b`, intermediate root `x`, and the third node `u`. -/
structure Data where
  a : ℝ
  b : ℝ
  x : ℝ
  u : ℝ
  p : ℝ
  z : ℝ
  bp : 0 < b
  bx : b < x
  xu : x < u
  ul : u < 1
  pp : 1 ≤ p
  pa : p * x * b < a
  ab : a < b
  endZ : z = 0 ∨ z = 1

namespace Data

variable (S : Data)

def P := S.p * S.x
def α := S.a / S.b
def θ := 1 - S.α
def d := (S.b - S.a) / (S.u - S.b)
def k := (S.u - S.b) / (1 - S.b)
def y := (S.x - S.b) / (S.u - S.b)
def A := S.p * (S.u - S.b) / (1 - S.a)
def J := S.p * (S.x - S.b) / (1 - S.a)
def m := S.α / (S.α - S.P)
def L := 1 - S.z * S.x
def B := (1 - S.z * S.b) / (S.y * S.θ)
def C := (S.u * (1 - S.z * S.u) + S.p * (S.u - S.x) * (S.u - S.b) / (1 - S.u) -
  S.J * (S.b - S.a)) / (S.u - S.a)
def n := S.P / (1 - S.P)
def s := S.θ / (1 - S.P)
def q := S.J / S.L
def D := S.z * (S.x - S.b) / (S.θ * S.L)
def g := S.A * S.d * (S.m - 1) / S.J
def c := min 1 S.g

/-- Scalar coefficients used in the positivity argument. -/
def chart : Chart where
  A := S.A
  J := S.J
  m := S.m
  k := S.k
  d := S.d
  B := S.B
  C := S.C
  y := S.y
  L := S.L
  c := S.c

theorem xp : 0 < S.x := S.bp.trans S.bx
theorem up : 0 < S.u := S.xp.trans S.xu
theorem xl : S.x < 1 := S.xu.trans S.ul
theorem bu : S.b < S.u := S.bx.trans S.xu
theorem bl : S.b < 1 := S.bu.trans S.ul
theorem au : S.a < S.u := S.ab.trans S.bu
theorem al : S.a < 1 := S.ab.trans S.bl
theorem p_pos : 0 < S.p := one_pos.trans_le S.pp
theorem xP : S.x ≤ S.P := le_mul_of_one_le_left S.xp.le S.pp
theorem Pp : 0 < S.P := S.xp.trans_le S.xP
theorem ap : 0 < S.a := (mul_pos S.Pp S.bp).trans S.pa
theorem αp : 0 < S.α := div_pos S.ap S.bp
theorem αl : S.α < 1 := (div_lt_one S.bp).2 S.ab
theorem Pα : S.P < S.α := (lt_div_iff₀ S.bp).2 S.pa
theorem Pl : S.P < 1 := S.Pα.trans S.αl
theorem θp : 0 < S.θ := sub_pos.mpr S.αl
theorem np : 0 < S.n := div_pos S.Pp (sub_pos.mpr S.Pl)
theorem sp : 0 < S.s := div_pos S.θp (sub_pos.mpr S.Pl)
theorem sl : S.s < 1 :=
  (div_lt_one (sub_pos.mpr S.Pl)).2 (sub_lt_sub_left S.Pα 1)
theorem dp : 0 < S.d := div_pos (sub_pos.mpr S.ab) (sub_pos.mpr S.bu)
theorem kp : 0 < S.k := div_pos (sub_pos.mpr S.bu) (sub_pos.mpr S.bl)
theorem yp : 0 < S.y := div_pos (sub_pos.mpr S.bx) (sub_pos.mpr S.bu)
theorem yl : S.y < 1 :=
  (div_lt_one (sub_pos.mpr S.bu)).2 (sub_lt_sub_right S.xu S.b)
theorem Ap : 0 < S.A := div_pos (mul_pos S.p_pos (sub_pos.mpr S.bu)) (sub_pos.mpr S.al)
theorem Jp : 0 < S.J := div_pos (mul_pos S.p_pos (sub_pos.mpr S.bx)) (sub_pos.mpr S.al)
theorem JA : S.J < S.A := by
  unfold J A
  gcongr
  · exact sub_pos.mpr S.al
  · exact S.p_pos
  · exact S.xu

theorem JP : S.J < S.P := by
  rw [J, P, div_lt_iff₀ (sub_pos.mpr S.al)]
  have hx : S.a * S.x < S.b := (mul_lt_of_lt_one_right S.ap S.xl).trans S.ab
  apply (mul_lt_mul_iff_right₀ S.p_pos).2 at hx
  linarith only [hx]

theorem zp : 0 ≤ S.z := by rcases S.endZ with h | h <;> simp [h]
theorem zl : S.z ≤ 1 := by rcases S.endZ with h | h <;> simp [h]
theorem lowerL : 1 - S.x ≤ S.L :=
  sub_le_sub_left (mul_le_of_le_one_left S.xp.le S.zl) 1
theorem Lp : 0 < S.L := (sub_pos.mpr S.xl).trans_le S.lowerL
theorem LP : 1 - S.P ≤ S.L := (sub_le_sub_left S.xP 1).trans S.lowerL
theorem Bp : 0 < S.B := div_pos
  (sub_pos.mpr ((mul_le_of_le_one_left S.bp.le S.zl).trans_lt S.bl))
  (mul_pos S.yp S.θp)

theorem mp : 1 < S.m :=
  (one_lt_div (sub_pos.mpr S.Pα)).2 (sub_lt_self _ S.Pp)
theorem gp : 0 < S.g :=
  div_pos (mul_pos (mul_pos S.Ap S.dp) (sub_pos.mpr S.mp)) S.Jp
theorem cp : 0 < S.c := lt_min one_pos S.gp
theorem cl : S.c ≤ 1 := min_le_left _ _
theorem qp : 0 < S.q := div_pos S.Jp S.Lp
theorem qn : S.q < S.n := by
  unfold q n
  exact lt_of_lt_of_le (div_lt_div_of_pos_right S.JP S.Lp)
    (div_le_div_of_nonneg_left S.Pp.le (sub_pos.mpr S.Pl) S.LP)

theorem Dp : 0 ≤ S.D :=
  div_nonneg (mul_nonneg S.zp (sub_nonneg.mpr S.bx.le)) (mul_pos S.θp S.Lp).le

theorem cross : S.c * S.J ≤ S.A * S.d * (S.m - 1) :=
  (le_div_iff₀ S.Jp).mp (show S.c ≤ S.g from min_le_right _ _)

end Data

end
end SPR.N9.Variance

