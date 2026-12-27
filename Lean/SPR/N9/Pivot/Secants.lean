import SPR.N9.Pivot.Form
import SPR.N8.Central.Price

/-!
# One slope bound for both the quartic and the quintic
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

/-- The formal leading coefficient may vanish. -/
structure Probe (A : Layout) (p : ℝ[X]) : Prop where
  degree : p.natDegree ≤ 5
  top : 0 ≤ p.coeff 5
  intercept : 0 ≤ p.eval 0
  terminal : 0 ≤ p.eval A.n
  at_a : 0 < read p A.N A.n A.a
  at_b : 0 < read p A.N A.n A.b
  at_x : 0 < read p A.N A.n A.x
  at_y : 0 < read p A.N A.n A.y
  early : -step A.a A.b A.u < changeLog (read p A.N A.n A.a) (read p A.N A.n A.b)
  late : changeLog (read p A.N A.n A.x) (read p A.N A.n A.y) <
    step A.x A.y A.a + step A.x A.y A.b - step A.x A.y A.u

namespace Probe

variable {A : Layout} {p : ℝ[X]} (R : Probe A p) {i j Z : ℝ}
include R

local notation "G" => read p A.N A.n
local notation "T" => gap (first p A.N A.n) (last p A.N A.n) A.N A.n

theorem end_nn : 0 ≤ last p A.N A.n :=
  div_nonneg R.terminal (mul_pos (A.dp.trans (A.dN.trans A.Nn)) (sub_pos.mpr A.Nn)).le

theorem start_nn : 0 ≤ mass p A.N A.n :=
  div_nonneg R.intercept (mul_pos (A.dp.trans A.dN) (A.dp.trans (A.dN.trans A.Nn))).le

theorem slope_lt (hi : 0 < i) (hj : i < j) (hn : j < A.N) :
    Mirror.slope G i j =
      p.coeff 5*(i+j) + linear p A.N A.n - mass p A.N A.n/(i*j) + T i j :=
  secant R.degree (A.dp.trans A.dN) A.Nn hi hj (hj.trans hn).ne' hn.ne'
    (hj.trans (hn.trans A.Nn)).ne' (hn.trans A.Nn).ne'

theorem past (ht : 0 ≤ T A.x A.y) (hi : 0 < i) (hj : i < j)
    (hx : i ≤ A.x) (hy : j ≤ A.y) : Mirror.slope G i j ≤ Mirror.slope G A.x A.y := by
  have hr : T i j ≤ T A.x A.y := by
    rcases le_total 0 (T i j) with h|h
    · exact increase R.end_nn hx hy (A.xy.trans A.yN) A.yN A.Nn h
    exact h.trans ht
  rw [R.slope_lt hi hj (hy.trans_lt A.yN),R.slope_lt A.xp A.xy A.yN]
  exact add_le_add (sub_le_sub (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) R.top) _)
    (div_le_div_of_nonneg_left R.start_nn (mul_pos hi (hi.trans hj))
      (mul_le_mul hx hy (hi.trans hj).le A.xp.le))) hr

theorem fall : T A.x A.y < 0 := by
  by_contra! ht
  exact not_ordered A.ab A.bu (A.uv.trans A.vx) A.xy R.at_a R.at_b R.at_x R.at_y
    R.early R.late (R.past ht A.ap A.ab (A.ab.trans A.bx).le (A.bx.trans A.xy).le)
    (R.past ht A.ap (A.ab.trans A.bx) (A.ab.trans A.bx).le A.xy.le)

theorem early_gap (hi : i ≤ A.x) (hj : j ≤ A.y) : T i j < 0 := by
  by_contra! h
  exact R.fall.not_ge (h.trans (increase R.end_nn hi hj (A.xy.trans A.yN) A.yN A.Nn h))

theorem quartic (hq : p.coeff 5 = 0) : 0 < p.coeff 4 := by
  have ht : 0 < changeLog (G A.a) (G A.b) := (neg_pos.mpr (step_neg A.ab A.bu)).trans R.early
  have hz : G A.a < G A.b :=
    (Real.log_lt_log_iff R.at_a R.at_b).mp (sub_pos.mp ht)
  have hs : 0 < Mirror.slope G A.a A.b := div_pos (sub_pos.mpr hz) (sub_pos.mpr A.ab)
  rw [R.slope_lt A.ap A.ab (A.bx.trans (A.xy.trans A.yN)),linear,hq] at hs
  linarith only [hs,R.early_gap (A.ab.trans A.bx).le (A.bx.trans A.xy).le,
    div_nonneg R.start_nn (mul_pos A.ap A.bp).le]

theorem earlier {P : ℝ} (hp : P ≤ mass p A.N A.n) (hz : A.n < Z)
    (hi : 0 < i) (hj : i < j) (hd : j ≤ A.d) :
    Mirror.slope G i j + P/(i*j) ≤ Mirror.slope G A.d Z + P/(A.d*Z) := by
  have hm := across R.end_nn A.dx A.xy A.yN A.Nn hz R.fall
  have ht := R.early_gap (hj.le.trans (hd.trans A.dx.le)) (hd.trans (A.dx.trans A.xy).le)
  have dz := A.dN.trans (A.Nn.trans hz)
  rw [R.slope_lt hi hj (hd.trans_lt A.dN),secant R.degree (A.dp.trans A.dN)
    A.Nn A.dp dz A.dN.ne' (A.Nn.trans hz).ne (A.dN.trans A.Nn).ne' hz.ne]
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hp) (mul_pos hi (hi.trans hj))
    (mul_le_mul (hj.le.trans hd) (hd.trans dz.le) (hi.trans hj).le A.dp.le)
  rw [sub_div,sub_div] at h
  linarith only [h,ht,hm,mul_le_mul_of_nonneg_left
    (add_le_add (hj.le.trans hd) (hd.trans dz.le)) R.top]

end Probe

end
end SPR.N9.Pivot

