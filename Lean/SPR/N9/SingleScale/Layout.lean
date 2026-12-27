import SPR.N9.OuterOdds.Invoice
import SPR.N9.OuterOdds.Midpoint

/-!
# One set of relative positions for the two Single words

The first contact is moved to zero and the fourth to one. The parameters
only measure distances. No rescaled box is created.
-/
noncomputable section
namespace SPR.N9.SingleScale

/-- The real nodes used for the comparison. In particular j and ν
are allowed to coincide. -/
structure Layout where
  r : ℝ
  a : ℝ
  η : ℝ
  b : ℝ
  c : ℝ
  s : ℝ
  i : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  x : ℝ
  β : ℝ
  h : ℝ
  j : ℝ
  ν : ℝ
  δ : ℝ
  rp : 0 < r
  ra : r < a
  ae : a < η
  eb : η < b
  bc : b < c
  cw : c < 1
  ws : 1 < s
  wi : 1 < i
  su : s < u
  iu : i < u
  uv : u < v
  vd : v < d
  dx : d < x
  xb : x < β
  bh : β < h
  hj : h < j
  jd : j < δ
  hn : h < ν
  nd : ν < δ

namespace Layout
variable (t : Layout)

theorem ap : 0 < t.a := t.rp.trans t.ra
theorem ep : 0 < t.η := t.ap.trans t.ae
theorem bp : 0 < t.b := t.ep.trans t.eb
theorem cp : 0 < t.c := t.bp.trans t.bc
theorem bw : t.b < 1 := t.bc.trans t.cw
theorem ew : t.η < 1 := t.eb.trans t.bw
theorem aw : t.a < 1 := t.ae.trans t.ew
theorem rw : t.r < 1 := t.ra.trans t.aw
theorem sp : 0 < t.s := one_pos.trans t.ws
theorem up : 1 < t.u := t.ws.trans t.su
theorem vp : 1 < t.v := t.up.trans t.uv
theorem dp : 1 < t.d := t.vp.trans t.vd
theorem xw : 1 < t.x := t.dp.trans t.dx
theorem xp : 0 < t.x := one_pos.trans t.xw
theorem βp : 0 < t.β := t.xp.trans t.xb
theorem hp : 0 < t.h := t.βp.trans t.bh
theorem jp : 0 < t.j := t.hp.trans t.hj
theorem np : 0 < t.ν := t.hp.trans t.hn
theorem δp : 0 < t.δ := t.np.trans t.nd

def p := t.a / t.η
def q := t.r / t.a
def μ := t.r * t.s / (t.c * t.η)
def o := (t.s - 1) / (1 - t.a)
def σ := (t.s - t.a) * (1 - t.c) / ((t.c - t.a) * (1 - t.η))
def X := 1 / t.x
def I := 1 / t.i
def V := 1 / t.v
def T := 1 / t.u
def N := 1 / t.ν
def D := 1 / t.d
def κ := 1 / t.β
def H := (t.h - t.x) / t.h
def J := (t.j - t.x) / t.j
def K := (t.β - t.x) / t.β
def M := (t.ν - t.x) / t.ν
def Z := (t.δ - t.x) / t.δ
def φ := t.H / t.M
def rise := 1 + t.b / (t.x - t.b) * t.H

end Layout

variable (C : Pole44.Chart)

/-- Real distance in the prescribed unit. -/
def rel (t : ℝ) := (t - C.τ) / (C.w - C.τ)

theorem rel_mono : StrictMono (rel C) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.mpr C.τw)

@[simp] theorem first : rel C C.τ = 0 := by rw [rel,sub_self,zero_div]
@[simp] theorem fourth : rel C C.w = 1 :=
  div_self (sub_pos.mpr C.τw).ne'

theorem diff (t u : ℝ) : rel C t - rel C u = (t - u) / (C.w - C.τ) := by
  rw [rel, rel, ← sub_div, sub_sub_sub_cancel_right]

theorem factor (t : ℝ) :
    (rel C t - rel C C.x) / rel C t = OuterOdds.gap C t := by
  rw [diff, rel, div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  rfl

def readout : Layout where
  r := rel C C.r
  a := rel C C.a
  η := rel C C.η
  b := rel C C.b
  c := rel C C.c
  s := rel C C.s
  i := rel C C.i
  u := rel C C.u
  v := rel C C.v
  d := rel C C.d
  x := rel C C.x
  β := rel C C.β
  h := rel C C.h
  j := rel C C.j
  ν := rel C C.ν
  δ := rel C C.δ
  rp := (first C).symm.trans_lt (rel_mono C C.τr)
  ra := rel_mono C C.ra
  ae := rel_mono C (C.aρ.trans C.ρη)
  eb := rel_mono C C.ηb
  bc := rel_mono C C.bc
  cw := (rel_mono C C.cw).trans_eq (fourth C)
  ws := (fourth C).symm.trans_lt (rel_mono C C.ws)
  wi := (fourth C).symm.trans_lt (rel_mono C (C.wπ.trans C.πi))
  su := rel_mono C C.su
  iu := rel_mono C C.iu
  uv := rel_mono C C.uv
  vd := rel_mono C C.vd
  dx := rel_mono C C.dx
  xb := rel_mono C C.xβ
  bh := rel_mono C C.βh
  hj := rel_mono C C.hj
  jd := rel_mono C C.jδ
  hn := rel_mono C C.hν
  nd := rel_mono C (C.νN.trans C.Nδ)

end SPR.N9.SingleScale
end
