import SPR.N8.Chord44.Width

/-!
# Endpoint price at a and b

The upper end is positive at a and negative at b. Compare the full
even width with the very same lower quartic at both points. The
upper bound for the ratio is strict even if some widths vanish.
-/

namespace SPR.N8.Chord44.Expanded

open Polynomial

noncomputable section

variable (P : Expanded)

theorem Fa : 0 < -P.F.eval P.a := by
  have h := P.low
  have hn : P.F ≠ 0 := by intro hz; have := P.low_pos; simp [hz] at this
  have hp := (h.top P.low_pos P.pos).1
  have ha := sub_neg.mpr (P.first.trans (P.head.trans P.ra))
  have hi := sub_pos.mpr (P.ab.trans P.bi)
  have hk := sub_pos.mpr (P.ab.trans (P.bx.trans P.xk))
  have hl := sub_pos.mpr (P.ab.trans P.bn)
  rw [h.factor hn]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp ha) hi) hk) hl)

theorem earlier : -P.F.eval P.a < P.E.eval P.a := by linarith only [P.f_a]

theorem dα : P.dist P.α < P.T := P.near_lt P.first (P.head.trans P.ra)

theorem dαA : P.A < P.dist P.α := by
  have h := P.first.trans (P.head.trans P.ra)
  rw [P.A_eq,P.near h]
  exact (one_lt_div (sub_pos.mpr h)).mpr (sub_lt_sub_right P.ab _)

theorem n1 : P.dist P.n < 1 := P.small P.bn

/-- Homogeneous reading of the actual lower quartic. -/
theorem read_F (x y t : ℝ) (he : (x + y) * t = P.a * x + P.b * y) :
    (x + y) ^ 4 * P.F.eval t = P.F.eval P.a *
      ((x + P.dist P.α * y) * (x + P.I * y) * (x + P.K * y) * (x + P.dist P.n * y)) := by
  have hn : P.F ≠ 0 := by intro hz; have := P.low_pos; simp [hz] at this
  have lin (r : ℝ) (h : r < P.a ∨ P.b < r) :
      (x+y)*(r-t) = (r-P.a)*(x+P.dist r*y) := by
    linear_combination -he - y * (P.outside h)
  have h₁ := lin P.α (.inl (P.first.trans (P.head.trans P.ra)))
  have h₂ := lin P.i (.inr P.bi)
  have h₃ := lin P.k (.inr (P.bx.trans P.xk))
  have h₄ := lin P.n (.inr P.bn)
  rw [P.low.factor hn t,P.low.factor hn P.a]
  calc
    _ = P.F.leadingCoeff * ((x+y)*(P.α-t))*((x+y)*(P.i-t)) *
        ((x+y)*(P.k-t))*((x+y)*(P.n-t)) := by ring
    _ = _ := by rw [h₁,h₂,h₃,h₄]; unfold Layout.I Layout.K; ring

theorem FK : P.R < P.p * P.I * P.K := by
  have h := P.read_F 0 1 P.b (by ring)
  simp only [zero_add,mul_one,one_pow,one_mul] at h
  have h₁ : P.A*P.R*P.E.eval P.a < -P.F.eval P.b := by
    rw [← P.Eb]
    linarith only [P.f_b]
  have hd := P.Ap.trans P.dαA
  have hi := P.Ip
  have hk := P.Kp
  have hp := P.Ea
  have hn := P.pos_far P.bn
  have h₃ := P.Fa
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_of_mul_lt_mul_left _ P.Ap.le
  calc
    _ = P.A*P.R*P.E.eval P.a := by ring
    _ < _ := h₁
    _ = -P.F.eval P.a*(P.dist P.α*P.I*P.K*P.dist P.n) := by rw [h]; ring
    _ ≤ P.E.eval P.a*(P.T*P.I*P.K*1) := by
      have ht := P.Tp
      have he := P.earlier.le
      have hf := P.dα.le
      have hg := P.n1.le
      gcongr
    _ = _ := by rw [← P.Ap_eq]; ring

theorem RXY : P.R < P.p * P.X * P.Y := by
  apply P.FK.trans_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left P.IX.le P.pp.le) P.KY.le
    P.Kp.le (mul_pos P.pp P.Xp).le

end
end SPR.N8.Chord44.Expanded
