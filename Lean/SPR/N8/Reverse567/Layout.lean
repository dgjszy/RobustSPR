import Mathlib.Tactic

/-!
# Physical order for the reciprocal reading 012334566

Keep the original physical origin. Adjacent - band comparisons initially give
closed inequalities at the two unselected weak roots.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

/-- The nine contacts and all four sets of endpoint roots. -/
structure Layout where
  α : ℝ
  z : ℝ
  r : ℝ
  a : ℝ
  ρ : ℝ
  η : ℝ
  ξ : ℝ
  π : ℝ
  b : ℝ
  s : ℝ
  u : ℝ
  i : ℝ
  A : ℝ
  v : ℝ
  d : ℝ
  x : ℝ
  k : ℝ
  Y : ℝ
  γ : ℝ
  n : ℝ
  y : ℝ
  j : ℝ
  p : ℝ
  N : ℝ
  δ : ℝ
  q : ℝ
  l : ℝ
  c : ℝ
  h : ℝ
  O : ℝ
  αp : 0 < α
  αz : α < z
  zr : z < r
  ra : r < a
  aρ : a < ρ
  ρη : ρ < η
  ηξ : η < ξ
  ξπ : ξ < π
  πb : π < b
  bs : b < s
  su : s < u
  ui : u < i
  iA : i < A
  Av : A < v
  vd : v < d
  dx : d < x
  xk : x < k
  kY : k < Y
  Yγ : Y < γ
  γn : γ < n
  ny : n < y
  yj : y < j
  jp : j < p
  pN : p < N
  Nδ : N < δ
  δq : δ < q
  ql : q < l
  ρc : ρ ≤ c
  cπ : c ≤ π
  kh : k ≤ h
  hn : h ≤ n
  δO : δ < O

namespace Layout

variable (B : Layout)

theorem zp : 0 < B.z :=
  B.αp.trans B.αz

theorem rp : 0 < B.r :=
  B.zp.trans B.zr

theorem ap : 0 < B.a :=
  B.rp.trans B.ra

theorem ρp : 0 < B.ρ :=
  B.ap.trans B.aρ

theorem ηp : 0 < B.η :=
  B.ρp.trans B.ρη

theorem ξp : 0 < B.ξ :=
  B.ηp.trans B.ηξ

theorem πp : 0 < B.π :=
  B.ξp.trans B.ξπ

theorem bp : 0 < B.b :=
  B.πp.trans B.πb

theorem sp : 0 < B.s :=
  B.bp.trans B.bs

theorem up : 0 < B.u :=
  B.sp.trans B.su

theorem ip : 0 < B.i :=
  B.up.trans B.ui

theorem Ap : 0 < B.A :=
  B.ip.trans B.iA

theorem vp : 0 < B.v :=
  B.Ap.trans B.Av

theorem dp : 0 < B.d :=
  B.vp.trans B.vd

theorem xp : 0 < B.x :=
  B.dp.trans B.dx

theorem kp : 0 < B.k :=
  B.xp.trans B.xk

theorem Yp : 0 < B.Y :=
  B.kp.trans B.kY

theorem γp : 0 < B.γ :=
  B.Yp.trans B.Yγ

theorem np : 0 < B.n :=
  B.γp.trans B.γn

theorem yp : 0 < B.y :=
  B.np.trans B.ny

theorem jpos : 0 < B.j :=
  B.yp.trans B.yj

theorem pp : 0 < B.p :=
  B.jpos.trans B.jp

theorem Np : 0 < B.N :=
  B.pp.trans B.pN

theorem δp : 0 < B.δ :=
  B.Np.trans B.Nδ

theorem qp : 0 < B.q :=
  B.δp.trans B.δq

theorem lp : 0 < B.l :=
  B.qp.trans B.ql

theorem cp : 0 < B.c :=
  ((((B.αp.trans B.αz).trans B.zr).trans B.ra).trans B.aρ).trans_le B.ρc

theorem hp : 0 < B.h :=
  B.kp.trans_le B.kh

theorem Op : 0 < B.O :=
  B.δp.trans B.δO

theorem ac : B.a < B.c :=
  B.aρ.trans_le B.ρc

theorem cs : B.c < B.s :=
  (B.cπ.trans_lt B.πb).trans B.bs

theorem cd : B.c < B.d :=
  ((((((B.cπ.trans_lt B.πb).trans B.bs).trans B.su).trans B.ui).trans B.iA).trans B.Av).trans B.vd

theorem dj : B.d < B.j :=
  ((((B.dx.trans B.xk).trans_le B.kh).trans_le B.hn).trans B.ny).trans B.yj

theorem zc : B.z < B.c :=
  ((B.zr.trans B.ra).trans B.aρ).trans_le B.ρc

theorem zh : B.z < B.h :=
  ((((((B.zr.trans B.ra).trans B.ac).trans B.cs).trans B.su).trans
    (B.ui.trans (B.iA.trans B.Av))).trans B.vd).trans
    ((B.dx.trans B.xk).trans_le B.kh)

theorem rs : B.r < B.s :=
  ((((B.ra.trans B.aρ).trans_le B.ρc).trans_le B.cπ).trans B.πb).trans B.bs

theorem sh : B.s < B.h :=
  ((((((B.su.trans B.ui).trans B.iA).trans B.Av).trans B.vd).trans B.dx).trans B.xk).trans_le B.kh

theorem hl : B.h < B.l :=
  ((((((B.hn.trans_lt B.ny).trans B.yj).trans B.jp).trans B.pN).trans B.Nδ).trans B.δq).trans B.ql

def X (t : ℝ) := (B.r - t) * (B.s - t) * (B.h - t) * (B.l - t)

def T (t : ℝ) := t * ((B.c - t) * (B.d - t) * (B.j - t))

def lowE (t : ℝ) := (B.α - t) * (B.i - t) * (B.Y - t) * (B.O - t)

def highE (t : ℝ) := (B.ρ - t) * (B.π - t) * (B.γ - t) * (B.δ - t)

def lowH (t : ℝ) := (B.η - t) * (B.k - t) * (B.n - t)

def highH (t : ℝ) := (B.ξ - t) * (B.A - t) * (B.N - t)

end Layout

end
end SPR.N8.Reverse567
