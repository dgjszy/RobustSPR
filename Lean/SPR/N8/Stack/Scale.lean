import Mathlib.Tactic

/-!
# The scaled data of the three-pair exclusion
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

/-- The four free coordinates, early rate and three true distances.
The latter three have all been divided by F. -/
structure Scale where
  a : ℝ
  k : ℝ
  s : ℝ
  d : ℝ
  A : ℝ
  I : ℝ
  G : ℝ
  W : ℝ
  ap : 0 < a
  kp : 0 < k
  sp : 0 < s
  dp : 0 < d
  at' : a < 1
  kt : k < 1
  st : s < 1
  top : d * (1 - s) < 1
  Ap : 0 < A
  Ip : 0 < I
  It : I < 1

namespace Scale

variable (F : Scale)

def V := 1/F.a-1
def R := F.k^2*F.V
def q := F.s*F.R
def b := 1-1/(1+F.q)
def m := 1-(1-F.a)*(1-F.k^2)/(1+F.q)
def z := F.d*F.s
def y := F.d*(1-F.s)
def p := F.k/(1+(1-F.k)*F.z)
def g := (1-F.p)^2-F.p^2*(1-F.y)
def E := F.z/(1-F.y)*F.g
def δ := F.y*F.g
def h := 1/F.s-1
def D (l : ℝ) := (F.E-l)/(1+F.h*l)

theorem vp : 0 < F.V := sub_pos.mpr ((one_lt_div F.ap).mpr F.at')
theorem rp : 0 < F.R := mul_pos (sq_pos_of_pos F.kp) F.vp
theorem qp : 0 < F.q := mul_pos F.sp F.rp
theorem bp : 0 < F.b := sub_pos.mpr ((div_lt_one (add_pos one_pos F.qp)).mpr
  (lt_add_of_pos_right _ F.qp))
theorem zp : 0 < F.z := mul_pos F.dp F.sp
theorem yp : 0 < F.y := mul_pos F.dp (sub_pos.mpr F.st)
theorem yt : F.y < 1 := F.top
theorem pp : 0 < F.p := div_pos F.kp (add_pos one_pos (mul_pos (sub_pos.mpr F.kt) F.zp))
theorem pt : F.p < 1 := (div_lt_one (add_pos one_pos (mul_pos (sub_pos.mpr F.kt) F.zp))).mpr
  (F.kt.trans (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr F.kt) F.zp)))
theorem hp : 0 < F.h := sub_pos.mpr ((one_lt_div F.sp).mpr F.st)
theorem gt : F.g < 1 := (sub_le_self _ (mul_nonneg (sq_nonneg F.p)
  (sub_pos.mpr F.yt).le)).trans_lt (pow_lt_one₀ (sub_pos.mpr F.pt).le
    (sub_lt_self _ F.pp) (by decide))

end Scale

end
end SPR.N8.Stack
