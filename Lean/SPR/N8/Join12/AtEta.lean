import SPR.N8.Join12.Distances
import SPR.N8.Estimate12.Amount

/-!
# The physical data in the units of the lower odd root
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)
def unitη := B.k - B.η
def normη (t : ℝ) := (t - B.η) / B.unitη

/-- The gain is homogeneous of degree one, the ratio of gains of degree zero. -/
def estimate : Estimate12.Frame where
  ξ := B.normη B.ξ
  i := B.normη B.i
  A := B.normη B.A
  v := B.normη B.v
  d := B.normη B.d
  x := B.normη B.x
  h := B.normη B.h
  Y := B.normη B.Y
  n := B.normη B.n
  j := B.normη B.j
  p := B.normη B.p
  N := B.normη B.N
  δ := B.normη B.δ
  q := B.normη B.q
  l := B.normη B.l
  O := B.normη B.O
  θ := B.θ
  G := B.G / B.unitη
  u := B.U B.v
  w := B.U B.x

/-- The price on the physical axis before scaling at η. -/
def price (t : ℝ) :=
  B.g * (B.d - t) * (B.j - t) * (B.k - t) * (B.n - t)/
    ((B.h - t) * (B.l - t) * (B.i - t) * (B.Y - t) * (B.O - t))

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem unitη_pos : 0 < B.unitη := sub_pos.mpr (H.ηi.trans H.ik)
omit H in
theorem normη_zero : B.normη B.η = 0 := by simp [Frame.normη]
theorem normη_one : B.normη B.k = 1 := div_self H.unitη_pos.ne'
theorem normη_lt {t u : ℝ} (h : t < u) : B.normη t < B.normη u :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) H.unitη_pos

theorem estimate_order : Estimate12.Order B.estimate := by
  refine ⟨?_, H.normη_lt H.ξi, H.normη_lt H.iA, H.normη_lt H.Av, H.normη_lt H.vd,
    H.normη_lt H.dx, ?_, ?_, H.normη_lt H.hn, ?_, H.normη_lt (H.ny.trans H.yj),
    H.normη_lt H.jp, H.normη_lt H.pN, H.normη_lt H.Nd, H.normη_lt H.dq, H.normη_lt H.ql,
    H.normη_lt H.dO⟩
  · exact normη_zero (B := B) ▸ H.normη_lt H.ex
  · exact (H.normη_lt H.xk).trans_eq H.normη_one
  · exact lt_of_eq_of_lt H.normη_one.symm (H.normη_lt H.kh)
  · exact lt_of_eq_of_lt H.normη_one.symm (H.normη_lt H.kY)

theorem normη_W (t : ℝ) :
    B.estimate.W (B.normη t) = B.W t / B.unitη := by
  simp only [Estimate12.Frame.W, Frame.estimate, Frame.normη, ← sub_div,
    sub_sub_sub_cancel_right, gain _ _ _ _ _ _ _ _ H.unitη_pos, Frame.W]
  ring

theorem normη_resp (t : ℝ) :
    B.estimate.response (B.normη t) = B.response t / B.unitη := by
  simp only [Estimate12.Frame.response, Frame.estimate, Frame.normη, ← sub_div,
    sub_sub_sub_cancel_right, ratio _ _ _ _ _ H.unitη_pos, Frame.response]
  rw [div_mul_eq_mul_div]

end Valid

end
end SPR.N8.Data33
