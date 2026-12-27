import SPR.N8.Reverse567.Majorant

/-!
# The two residue bounds as functions of the first pole

Distances are measured from the same n. The fixed second pole is L.
The variable d is the distance to the first pole. Its contribution to
the value at v is r, so the other contribution is V − r.
-/

namespace SPR.N8.Intersection

noncomputable section

/-- Geometry and prices in the crossing lemma (240). -/
structure Model where
  E : ℝ
  Z : ℝ
  U : ℝ
  L : ℝ
  D : ℝ
  P : ℝ
  Q : ℝ
  V : ℝ
  W : ℝ
  C : ℝ
  X : ℝ
  zp : 0 < Z
  ze : Z < E
  zu : Z ≤ U
  pp : 0 < P
  pd : P < D
  dq : D < Q
  ql : Q < L
  wp : 0 < W
  wv : W < V
  cp : 0 < C
  sign : V < X * (Z + L)

namespace Model

variable (M : Model)

def ν := (M.V - M.W + M.C) / M.E
def gap := M.X * (M.Z + M.L) - M.V
def g := M.Z * M.gap / (M.X * (M.Z + M.L) + M.ν * M.L)
def rn (d : ℝ) := d * (M.V + M.ν * M.L) / (M.L + d)
def rx (d : ℝ) := (M.Z - d) * M.gap / (M.L + d)

def a (d : ℝ) := (1 - d / M.U) * M.P * M.Q / ((M.P + d) * (M.Q + d))
def b := (1 + M.L / M.U) * M.P * M.Q / ((M.L - M.P) * (M.L - M.Q))
def left (d r : ℝ) := (M.E - d) * r / d
def right (r : ℝ) := (M.E + M.L) * (M.V - r) / M.L
def cost (d r : ℝ) := M.left d r * M.a d - M.right r * M.b
def intercept (d r : ℝ) := M.right r * (1 - M.b) - M.left d r * (1 - M.a d)

/-- The masses at the auxiliary intersection, not at an actual contact. -/
def R := (M.E - M.g) * (M.V + M.ν * M.L) / (M.L + M.g)
def S := (M.E + M.L) * (M.V - M.ν * M.g) / (M.L + M.g)

theorem ep : 0 < M.E := M.zp.trans M.ze
theorem up : 0 < M.U := M.zp.trans_le M.zu
theorem dp : 0 < M.D := M.pp.trans M.pd
theorem qp : 0 < M.Q := M.dp.trans M.dq
theorem lp : 0 < M.L := M.qp.trans M.ql
theorem vp : 0 < M.V := M.wp.trans M.wv
theorem pl : M.P < M.L := M.pd.trans (M.dq.trans M.ql)
theorem νp : 0 < M.ν := div_pos (add_pos (sub_pos.mpr M.wv) M.cp) M.ep
theorem gapPos : 0 < M.gap := sub_pos.mpr M.sign

theorem den : 0 < M.X * (M.Z + M.L) + M.ν * M.L :=
  add_pos (M.vp.trans M.sign) (mul_pos M.νp M.lp)

theorem gp : 0 < M.g := div_pos (mul_pos M.zp M.gapPos) M.den

theorem gz : M.g < M.Z := by
  rw [g, div_lt_iff₀ M.den]
  exact mul_lt_mul_of_pos_left
    ((sub_lt_self _ M.vp).trans (lt_add_of_pos_right _ (mul_pos M.νp M.lp))) M.zp

theorem meet : M.rn M.g = M.rx M.g := by
  have h := div_mul_cancel₀ (M.Z * M.gap) M.den.ne'
  change M.g * _ = _ at h
  unfold rn rx
  congr 1
  unfold gap at h ⊢
  linarith only [h]

theorem massLeft {d : ℝ} (hd : 0 < d) :
    M.left d (M.rn d) = (M.E - d) * (M.V + M.ν * M.L) / (M.L + d) := by
  rw [left, rn]
  have hl := M.lp
  field_simp

theorem massRight {d : ℝ} (hd : 0 < d) :
    M.right (M.rn d) = (M.E + M.L) * (M.V - M.ν * d) / (M.L + d) := by
  rw [right, rn]
  have hl := M.lp
  field_simp
  ring

theorem balance {d : ℝ} (hd : 0 < d) :
    M.right (M.rn d) - M.left d (M.rn d) = M.W - M.C := by
  rw [M.massRight hd, M.massLeft hd, ← sub_div, div_eq_iff (add_pos M.lp hd).ne']
  have h : M.ν * M.E = M.V - M.W + M.C := div_mul_cancel₀ _ M.ep.ne'
  linear_combination -(M.L + d) * h

theorem bp : 0 < M.b :=
  div_pos (mul_pos (mul_pos (add_pos zero_lt_one (div_pos M.lp M.up)) M.pp) M.qp)
    (mul_pos (sub_pos.mpr M.pl) (sub_pos.mpr M.ql))

theorem ap {d : ℝ} (h : 0 < d) (hz : d < M.Z) : 0 < M.a d := by
  have hu := M.up
  have hd := hz.trans_le M.zu
  have hp := M.pp
  have hq := M.qp
  have he := sub_pos.mpr ((div_lt_one hu).mpr hd)
  unfold a
  positivity

end Model
end
end SPR.N8.Intersection
