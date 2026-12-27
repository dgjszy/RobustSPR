import Mathlib.Tactic

/-!
# Dimensionless data for the two middle and three terminal rows
-/

namespace SPR.N8.Envelope

noncomputable section

/-- Translate the pivot to 0 and scale the sixth contact to 1. The actual
origin is at −τ. In particular U must still be the physical position of n
in the chosen unit. -/
structure Scene where
  z : ℝ
  D : ℝ
  m : ℝ
  H : ℝ
  k : ℝ
  Y : ℝ
  γ : ℝ
  τ : ℝ
  a : ℝ
  B : ℝ
  T : ℝ
  Ω : ℝ
  ε : ℝ
  r : ℝ
  ratio : ℝ
  bx : ℝ
  bn : ℝ

namespace Scene

variable (S : Scene)

def n := 1 + S.z
def i := 1 - S.H
def c := S.z + S.D
def δ := S.n + S.D
def U := S.n + S.τ
def E := S.z + S.m
def J := S.γ - S.Y - S.B
def debt := S.B * (S.γ - S.i) - S.T
def K := 3 * S.τ ^ 2 / (3 * S.τ + 1)
def Tstar := S.δ / (S.δ + S.Ω)
def V := 1 - S.m * (1 - S.Tstar) / (S.c + S.m)
def Xprice :=
  S.Y + (S.Y - 1) * (S.H / (S.k - 1)) * S.bx * ((S.c + S.Ω) / (S.δ + S.Ω)) *
    (S.n / S.z) * (1 + S.ε)
def terminal := S.bn * S.n / (S.δ + S.Ω) * (S.δ - S.γ) / (S.n - S.k)
def b₀ := (S.n ^ 2 + S.n + 1) / (2 * S.n + 1)
def b₁ := (S.n ^ 2 + S.n + 1) / (S.n + 2)
def C := S.b₁ * S.D * (1 + S.K) / (S.z * (S.δ * S.n + (S.δ + S.z) * S.K))
def X := S.b₀ * S.c / (S.z * S.δ)

/-- Strict order and the even and odd coefficient budgets. B is the early
even gap, T the product of two distances from α, r the first odd gap.
The two gains bx and bn use the same odd amplitude ratio. -/
structure Valid : Prop where
  zp : 0 < S.z
  dp : 0 < S.D
  mp : 0 < S.m
  mh : S.m < S.H
  ht : S.H < 1
  ok : 1 < S.k
  ky : S.k < S.Y
  yg : S.Y < S.γ
  gn : S.γ < S.n
  tp : 0 < S.τ
  ap : 0 < S.a
  bp : 0 < S.B
  jp : 0 < S.J
  op : S.J ≤ S.Ω
  ep : 0 < S.ε
  first : 0 < S.T
  loss : S.a * (S.i - S.B) < S.T
  reserve : (1 + S.K) * (S.Ω - S.J) ≤ S.J * (S.δ - S.Y) - S.debt
  debtCost : S.T * (S.γ + S.a) < S.debt * (S.δ - S.i)
  alpha : S.i - S.B < S.a
  gain : S.i - S.B < S.ε * (1 + S.a)
  distance : S.m < S.D * (S.n + S.m)
  rp : 0 < S.r
  short : S.r * S.k < S.D * (S.n - S.i)
  width : S.r * (S.n - S.i + S.k) < (S.k - S.i) * (S.n - S.i)
  price : S.n + S.k * S.r / (S.n - S.i) < S.n * S.ratio
  x : S.ratio / (1 + S.r) ≤ S.bx
  y : S.ratio * S.n / (S.n + S.r) ≤ S.bn

namespace Valid

variable {S} (h : S.Valid)

include h

theorem no : 1 < S.n := lt_add_of_pos_right _ h.zp
theorem np : 0 < S.n := zero_lt_one.trans h.no
theorem cp : 0 < S.c := add_pos h.zp h.dp
theorem nd : S.n < S.δ := lt_add_of_pos_right _ h.dp
theorem δp : 0 < S.δ := h.np.trans h.nd
theorem hp : 0 < S.H := h.mp.trans h.mh
theorem ip : 0 < S.i := sub_pos.mpr h.ht
theorem io : S.i < 1 := sub_lt_self _ h.hp
theorem mt : S.m < 1 := h.mh.trans h.ht
theorem ineq : S.i < S.n := h.io.trans h.no
theorem kp : 0 < S.k := zero_lt_one.trans h.ok
theorem oy : 1 < S.Y := h.ok.trans h.ky
theorem og : 1 < S.γ := h.oy.trans h.yg
theorem kn : S.k < S.n := h.ky.trans (h.yg.trans h.gn)
theorem omegaP : 0 < S.Ω := h.jp.trans_le h.op
theorem Kp : 0 < S.K := by
  have ht := h.tp
  unfold K
  positivity

theorem lp : 0 < S.ratio :=
  pos_of_mul_pos_right ((add_pos h.np (div_pos (mul_pos h.kp h.rp)
    (sub_pos.mpr h.ineq))).trans h.price) h.np.le

theorem bxPos : 0 < S.bx :=
  (div_pos h.lp (add_pos zero_lt_one h.rp)).trans_le h.x

theorem bnPos : 0 < S.bn :=
  (div_pos (mul_pos h.lp h.np) (add_pos h.np h.rp)).trans_le h.y

theorem oneT : S.Tstar < 1 :=
  (div_lt_one (add_pos h.δp h.omegaP)).mpr (lt_add_of_pos_right _ h.omegaP)

theorem Tp : 0 < S.Tstar := div_pos h.δp (add_pos h.δp h.omegaP)

theorem oneV : S.V < 1 :=
  sub_lt_self _ (div_pos (mul_pos h.mp (sub_pos.mpr h.oneT)) (add_pos h.cp h.mp))

theorem TV : S.Tstar < S.V := by
  rw [V, lt_sub_comm, div_lt_iff₀ (add_pos h.cp h.mp)]
  linarith only [mul_pos h.cp (sub_pos.mpr h.oneT)]

theorem vp : 0 < S.V := h.Tp.trans h.TV

end Valid
end Scene

end
end SPR.N8.Envelope
