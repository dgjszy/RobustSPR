import SPR.N9.Bend.Cap
import SPR.N9.Bend.Drop
import SPR.N9.Beam.Pay

/-!
# One first-order comparison at the true second mark
-/

namespace SPR.N9.Bend

noncomputable section


open Beam (line)

/-- The scaled distances from the second contact, directed toward the first one.
The third contact is one unit to the right. -/
structure Shape where
  n : ℝ
  p : ℝ
  s : ℝ
  c : ℝ
  V : ℝ
  D : ℝ
  H : ℝ
  J : ℝ
  L : ℝ
  M : ℝ
  Q : ℝ
  Z : ℝ
  τ : ℝ
  y : ℝ
  np : 0 < n
  nh : n ≤ 1 / 2
  pn : n < p
  s1 : 1 < s
  cs : s < c
  V1 : V < 1
  DV : D < V
  HD : H < D
  JH : J < H
  LJ : L < J
  ML : M < L
  QM : Q < M
  ZQ : Z < Q
  Zp : 0 < Z
  τn : 0 ≤ τ
  τh : τ ≤ n
  yp : 0 < y
  py : p * y < 1
  ny : 3 * (n * y) ≤ 1

namespace Shape
variable (P : Shape)

def δ := (P.D - P.H) + (P.J - P.L) + P.Z
def g := P.s - P.δ
def x := 3 / (4 * P.s)
def A (t : ℝ) := (1 - P.τ * t) * ((1 + t) * (1 + P.V * t) * (1 + P.M * t) * (1 + P.Q * t)) ^ 2
def Y (t : ℝ) := (1 + P.D * t) * (1 + P.J * t) * (1 + P.Z * t)
def W (t : ℝ) := (1 - P.n * t) * P.Y t
def B (t : ℝ) := (1 + P.H * t) * (1 + P.L * t)
def E (i : ℕ) (t : ℝ) := (1 - P.p * t) * (1 + P.s * t) * P.B t * (1 - P.n * t) ^ i
def F (i : ℕ) (t : ℝ) := P.W t * (1 + P.c * t) * (1 - P.n * t) ^ i
def a₁ := -P.τ + 2 * (1 + P.V + P.M + P.Q)
def e₁ (i : ℕ) := -P.p + P.s + P.H + P.L - i * P.n
def w₁ := -P.n + P.D + P.J + P.Z
def f₁ (i : ℕ) := P.w₁ + P.c - i * P.n
def price (i : ℕ) := (P.p + 1) * max 0 (((i : ℝ) - 1) * P.n - P.g)

theorem qpos : 0 < P.Q := P.Zp.trans P.ZQ
theorem mpos : 0 < P.M := P.qpos.trans P.QM
theorem lpos : 0 < P.L := P.mpos.trans P.ML
theorem jpos : 0 < P.J := P.lpos.trans P.LJ
theorem hpos : 0 < P.H := P.jpos.trans P.JH
theorem dpos : 0 < P.D := P.hpos.trans P.HD
theorem vpos : 0 < P.V := P.dpos.trans P.DV
theorem pp : 0 < P.p := P.np.trans P.pn
theorem sp : 0 < P.s := one_pos.trans P.s1
theorem xp : 0 < P.x := div_pos (by norm_num) (mul_pos (by norm_num) P.sp)
theorem xs : P.x * P.s = 3 / 4 := by
  have hs := P.sp
  unfold x
  field_simp
theorem x1 : P.x < 1 := by linarith only [P.xs,mul_lt_mul_of_pos_left P.s1 P.xp]
theorem ZL : P.Z < P.L := P.ZQ.trans (P.QM.trans P.ML)
theorem dp : 0 < P.δ := add_pos (add_pos (sub_pos.mpr P.HD)
    (sub_pos.mpr P.LJ)) P.Zp
theorem d1 : P.δ < 1 := by
  unfold δ
  linarith only [P.ZL,P.JH,P.DV,P.V1]
theorem gp : 0 < P.g := sub_pos.mpr (P.d1.trans P.s1)
theorem ny1 : P.n * P.y < 1 := by linarith only [P.ny]
theorem Yp : 0 < P.Y P.y :=
  mul_pos (mul_pos (Beam.line_pos P.yp P.dpos.le) (Beam.line_pos P.yp P.jpos.le))
    (Beam.line_pos P.yp P.Zp.le)
theorem Wp : 0 < P.W P.y := mul_pos (sub_pos.mpr P.ny1) P.Yp
theorem at_right {b : ℝ} (h : b < 1) : 0 < 1 - b * P.x :=
  sub_pos.mpr (((mul_lt_mul_of_pos_right h P.xp).trans_eq (one_mul _)).trans P.x1)

end Shape

end
end SPR.N9.Bend

