import SPR.N8.Bracket33.Dividend

/-!
# Clamping the observations at 1 and y with the same coefficient
-/

namespace SPR.N8.Tail33

noncomputable section

/-- A comparison function with poles h and L and a line of intercept e.
Only the last two signs depend on the choice of comparison. -/
structure Test (R : Frame) where
  L : ℝ
  e : ℝ
  c : ℝ
  cp : 0 < c
  qL : R.q < L
  atP : dividend R.h e c R.d R.j L R.p < 0
  atQ : 0 < dividend R.h e c R.d R.j L R.q

namespace Test

variable {R : Frame} (T : Test R)

def J (t : ℝ) := T.c * ((R.d - t) * (R.j - t)) / ((R.h - t) * (T.L - t))
def V := T.J R.v
def X := -T.J 1
def Z := T.e - R.v - T.V
def item (t : ℝ) := (R.h - t) * (T.e - t - T.J t) / ((R.p - t) * (R.q - t))

theorem cancel {t : ℝ} (hh : R.h ≠ t) :
    dividend R.h T.e T.c R.d R.j T.L t = (R.h - t) * (T.e - t - T.J t) := by
  unfold dividend J
  have h := sub_ne_zero.mpr hh
  rw [mul_sub (R.h - t) (T.e - t), mul_comm (R.h - t) (T.L - t),
    div_mul_eq_div_div, mul_div_cancel₀ _ h]
  
variable (H : Valid R)

include H

theorem compare {t : ℝ} (hv : R.v < t) (hp : t < R.p) (hh : R.h ≠ t) :
    T.item t < T.item R.v := by
  unfold item
  rw [← T.cancel hh, ← T.cancel H.vh.ne']
  exact Dividend.compare _ _ _ _ _ hv hp H.pq T.qL T.cp
    (H.d1.trans (H.q1.trans T.qL)) (H.jp.trans (H.pq.trans T.qL)) T.atP T.atQ

theorem at_one :
    (R.z - R.g) * (T.e - 1 + T.X) / ((R.P + R.z) * (R.Q + R.z)) <
    (R.E - R.g) * T.Z / ((R.P + R.E) * (R.Q + R.E)) := by
  convert T.compare H H.v1 H.p1 H.h1.ne' using 1 <;>
    simp only [Frame.z, Frame.E, Frame.g, Frame.P, Frame.Q, X, Z, V, item] <;> ring

theorem at_y :
    (R.y - R.h) * (R.y - T.e + T.J R.y) / ((R.p - R.y) * (R.q - R.y)) <
    (R.E - R.g) * T.Z / ((R.P + R.E) * (R.Q + R.E)) := by
  convert T.compare H (H.v1.trans H.y1) (H.yj.trans H.jp) H.hy.ne using 1
  · unfold item
    ring
  · unfold Frame.E Frame.g Frame.P Frame.Q Z V item
    ring

end Test

end
end SPR.N8.Tail33
