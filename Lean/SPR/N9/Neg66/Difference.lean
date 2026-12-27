import SPR.N9.Neg66.Read

/-!
# The residual price left by the same height and lower root
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

include S hn

theorem delta_lt : G.δ < loss G := by
  have hh : G.δ < t G*(G.V+G.Y) := S.early
  exact hh.trans (mul_lt_mul_of_pos_left (by linarith only [G.yh,shortH S hn]) (tp G))

theorem room : 0 < 1-high G.q-loss G := by
  have h := mul_lt_mul_of_pos (price S hn) (by linarith only [smallV S hn] :
    2/3+G.V < 5/3) (tp G) (by norm_num)
  unfold loss
  linarith only [h,Neg66.short G.qp (tested S hn).1,smallBudget G.qp]

omit S hn in
theorem height_eq :
    (C G-Z G)*((1-G.Y)*(1-G.Y-G.δ)) = G.δ*G.Y := by
  have hv := sub_pos.mpr G.y1
  have hh := sub_pos.mpr G.h1
  have hp := G.hp
  unfold C Z r δ
  field_simp
  ring

omit S hn in
theorem dt_pos (G : Gaps) (hh : G.q+t G < 1) : 0 < dt G :=
  sub_pos.mpr (r_lt (lt_add_of_pos_right _ (tp G)) hh)

theorem residual :
    C G-Z G < dt G/2+3*time G/5 := by
  have hd := delta_lt S hn
  have hy := y_bound S hn
  have hu := room S hn
  have hx := loss_pos G
  have hq := sub_pos.mpr G.y1
  have hh : 0 < 1-G.Y-G.δ := by linarith only [hd,hy,hu]
  have ht : 0 < 1-high G.q := by linarith only [hu,hx]
  have hs : (1-high G.q)*(1-high G.q-loss G) ≤ (1-G.Y)*(1-G.Y-G.δ) :=
    mul_le_mul (by linarith only [hy]) (by linarith only [hy,hd]) hu.le hq.le
  have hb : G.V < 2*time G := by
    rw [time,←mul_div_assoc,lt_div_iff₀ (add_pos one_pos G.vp)]
    linarith only [mul_lt_of_lt_one_right G.vp (smallV S hn)]
  have h := dt_pos G (t1 S)
  have hl := G.vp
  apply lt_of_mul_lt_mul_right _ (mul_pos hq hh).le
  rw [height_eq]
  linarith only [line_bound S hn,mul_lt_mul_of_pos hd hy (dp G) (G.yp.trans hy),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 5*dt G+3*G.V),
    mul_lt_mul_of_pos_right hb (mul_pos hq hh)]

end
end SPR.N9.Neg66
