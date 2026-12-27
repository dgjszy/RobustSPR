import SPR.N8.High33.Long

/-!
# The inverted pair on the translated tail
-/

namespace SPR.N8.Tail33

noncomputable section

/-- A final-pair comparison in which at least one of p or y has a
smaller angular value than q. The origin of these coordinates is ξ. -/
structure Tilt (R : Frame) where
  H : Valid R
  c : ℝ
  w : ℝ
  M : ℝ
  cp : 0 < c
  cw : c < w
  wi : w < R.i
  mp : 0 < M
  early : ∀ t, R.v ≤ t → R.U t = 1 + M * (t - w) / (t * (t - c))
  low : R.β < 7 / 10
  reserve : R.H + R.B < R.β
  paid : R.β * (M - R.o) ≤ R.T / 2
  last : R.B + R.T / (R.q + R.τ) < R.i
  reversed : ∃ t, R.n ≤ t ∧ t < R.q ∧ R.U t * R.f t < R.U R.q * R.f R.q

namespace Tilt

variable {R : Frame} (D : Tilt R)

def coeff (t : ℝ) := (D.w * (R.q + t - D.c) - t * R.q) / (t * (t - D.c))
def slope (_ : Tilt R) (t : ℝ) := (R.U R.q - R.U t) / (R.q - t)
def L (_ : Tilt R) := 1 - (R.n + R.q) * (R.n - R.i) / R.n ^ 2
def ε := D.M * D.L / R.q

include D

theorem ci : D.c < R.i := D.cw.trans D.wi
theorem cn : D.c < R.n := D.ci.trans (D.H.i1.trans D.H.n1)
theorem cq : D.c < R.q := D.cn.trans D.H.nq
theorem vn : R.v < R.n := D.H.v1.trans D.H.n1
theorem gap_pos : R.i < R.n := D.H.i1.trans D.H.n1
theorem wn : D.w < R.n := D.wi.trans D.gap_pos

theorem high {t : ℝ} (ht : R.v ≤ t) : 1 < R.U t := by
  have hc := D.wi.trans (D.H.iv.trans_le ht)
  rw [D.early t ht]
  exact lt_add_of_pos_right _ (div_pos (mul_pos D.mp (sub_pos.mpr hc))
    (mul_pos (D.H.vp.trans_le ht) (sub_pos.mpr (D.cw.trans hc))))

theorem uv : 1 < R.U R.v := D.high le_rfl
theorem ux : 1 < R.U 1 := D.high D.H.v1.le
theorem uy : 1 < R.U R.y := D.high (D.vn.trans D.H.ny).le
theorem up : 1 < R.U R.p := D.high (D.vn.trans D.H.npt).le
theorem uq : 1 < R.U R.q := D.high (D.vn.trans D.H.nq).le

theorem scaled_angle : R.f R.q * (R.q - R.A) < R.q := by
  rw [Frame.f, add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr D.H.Aq).ne']
  linarith only [D.last]

end Tilt

end
end SPR.N8.Tail33
