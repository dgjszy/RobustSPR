import SPR.N9.Outer.Six

/-!
# The 66 exclusion with both endpoints present

The first weak even root is zero. Divide off just one power of t from
the saturated spectrum, retaining the factor in its actual growth.
-/

namespace SPR.N9.Outer

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}

theorem both_lower {a c g x y : ℝ} {p : ℝ[X]} (hs : Sheet p 8) (hz : p.eval 0 = 0)
    (ha : 0 < a) (hac : a < c) (hcg : c < g)
    (za : p.eval a = 0) (zc : p.eval c = 0) (zg : p.eval g = 0)
    (hx : 0 < x) (hxy : x < y) (px : 0 < p.eval x) (py : 0 < p.eval y) :
    step x y 0 + 2 * (step x y a + step x y c + step x y g) ≤ growth x y p := by
  obtain ⟨q,he,hq⟩ := Sheet.divide_origin (m := 7) hs hz
  have hr : StrictMono ![a,c,g] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hac
    exact hcg
  have hp (i : Fin 3) : 0 < ![a,c,g] i := ha.trans_le (hr.monotone (Fin.zero_le i))
  have hqz (i : Fin 3) : q.eval (![a,c,g] i) = 0 := by
    have h : p.eval (![a,c,g] i) = 0 := by
      fin_cases i
      · exact za
      · exact zc
      exact zg
    rw [he,eval_mul,eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (hp i).ne'
  have hy := hx.trans hxy
  rw [he,eval_mul,eval_X] at px py
  have hp₁ := pos_of_mul_pos_right px hx.le
  have hp₂ := pos_of_mul_pos_right py hy.le
  have hb := (saturated hq hr.injective hp hqz hx hxy hp₁ hp₂).1
  rw [Fin.sum_univ_three] at hb
  rw [he,growth_mul (by simpa using hx.ne') (by simpa using hy.ne') hp₁.ne' hp₂.ne',growth_X]
  exact add_le_add le_rfl hb

theorem origin (R : Realization K b d) (he : d.chart.zero) : R.w 1 = 0 := by
  have ho := R.phase.hasOrigin.mpr (R.missing_zero.mp he)
  simp [Realization.w,ho]

theorem no_both (he : d.chart.zero) (ht : d.chart.top)
    (c : Mark R 1 true) (u : Mark R 5 false) (v : Mark R 5 true)
    (x : Mark R 6 false) (y : Mark R 6 true) : False := by
  have h := x.pair y
  have hz : (face K b false true false).eval 0 = 0 := by
    simp only [face,eval_add,eval_mul,block_zero (R.missing_zero.mp he),zero_mul,zero_add]
  have hh := both_lower (short_sheet R.ref true false (R.missing_top.mp ht)) hz
    c.pos (c.lt u (by decide)) (u.pair v)
    (c.zero _ _ (by decide) (by decide)) (u.zero _ _ (by decide) (by decide))
    (v.zero _ _ (by decide) (by decide))
    x.pos h (x.neighbor_pos true true true (by decide) (by decide))
    (y.neighbor_pos true true true (by decide) (by decide))
  have h₁ := step_left h c.pos (c.lt x (by decide))
  have h₂ := step_left h v.pos (v.lt x (by decide))
  have hu := six_upper u v x y
  rw [origin R he] at hu
  linarith only [hh,h₁,h₂,hu]

end SPR.N9.Outer

