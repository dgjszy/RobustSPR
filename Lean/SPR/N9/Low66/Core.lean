import SPR.N9.Low66.Tests

/-!
# The same shifted cubic coefficient excludes a nonpositive residual
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

theorem core_eq (G : Gaps) :
    core G = cubic G+(2-G.d)*G.B-G.X*(G.i+G.Y)+G.i*G.e := by
  unfold core cubic Gaps.R
  linear_combination G.ω*G.aq

include S

theorem source_bounds (hc : core G ≤ 0) :
    2*G.B < G.X*(G.i+G.Y) ∧ 1-G.a*(1+G.q) < G.X*(G.i+G.Y) := by
  have hp : 0 < G.X+G.Y-G.e := by linarith only [ex S.toCoeffs,G.yp]
  have ht : cubic G-G.d*G.B ≥ 0 := by
    linarith only [coeff3 S.toCoeffs,S.h₃,
      mul_nonneg (sub_nonneg.mpr G.dv.le) G.Bp,mul_nonneg G.vp.le G.Bp]
  constructor
  · linarith only [hc,ht,core_eq G,mul_pos G.ip G.ep]
  · have hh := core_eq G
    unfold cubic at hh
    linarith only [hc,hh,mul_pos G.ip hp,mul_pos G.ip G.ep,G.Bp,
      mul_lt_mul_of_pos_left (Ra (G := G)) G.qp]

theorem obstruction (h : testSign G) : 0 < core G := by
  by_contra! hc
  obtain ⟨h₁,h₂⟩ := source_bounds S hc
  have hy := low_root S h
  have hx := G.xy.trans hy
  have hi := add_pos G.ip G.yp
  have hp := G.yp.trans hy
  rcases le_total (5*G.q) 2 with hq|hq
  · have hr : G.X*(G.i+G.Y) < ceiling G*(G.i+ceiling G) :=
      mul_lt_mul_of_pos hx (add_lt_add_right hy G.i) G.xp (add_pos G.ip hp)
    have ha : 2*G.a*G.q < 2*G.i+ceiling G*(G.i+ceiling G) := by
      linarith only [h₁,hr,G.aq]
    linarith only [low_test S h hq,mul_lt_mul_of_pos_left ha (add_pos one_pos G.qp),
      mul_lt_mul_of_pos_left (h₂.trans hr) G.qp]
  have hx' : 3*G.X < 2*G.a := by linarith only [ratioX S,Ra (G := G)]
  have hh : G.a*(3*G.q-G.i-ceiling G) < 3*G.i := by
    linarith only [h₁,G.aq,mul_lt_mul_of_pos_right hx' hi,mul_lt_mul_of_pos_left hy G.ap]
  have hz : 3 < G.a*(3*(1+G.q)+2*(G.i+ceiling G)) := by
    linarith only [h₂,mul_lt_mul_of_pos_right hx' hi,mul_lt_mul_of_pos_left hy G.ap]
  linarith only [mul_lt_mul_of_pos_left hz G.ip,hh,mul_le_mul_of_nonneg_left
    (high_test S h hq) G.ap.le]

end
end SPR.N9.Low66
