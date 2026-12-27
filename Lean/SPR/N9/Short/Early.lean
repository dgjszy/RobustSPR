import SPR.N9.Short.Layout

/-!
# Both readings on the first pair from the same positive odd width
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable {m : ℕ} (L : Layout m)


theorem at_one {up : Bool} (p : Pin L.D 1 up) :
    L.Q.eval p.t = p.t * (L.D.P true).eval p.t * L.W.eval p.t := by
  have he := p.zero true false (by decide) (by decide)
  simp only [Q,W,Data.Q,Data.W,eval_add,eval_mul,eval_sub,eval_X] at he ⊢
  linarith only [he]

theorem one_pos {up : Bool} (p : Pin L.D 1 up) : 0 < L.Q.eval p.t := by
  rw [L.at_one p]
  exact mul_pos (mul_pos p.pos (p.sign true)) (L.valid.pos true _ p.pos)

/-- Extra last factor on the lower odd edge provides strict slack. -/
theorem first_log :
    step L.a L.b L.r + step L.a L.b L.u + step L.a L.b L.v +
      step L.a L.b L.γ + step L.a L.b L.j <
      step L.a L.b 0 + growth L.a L.b (L.D.P true) := by
  have he := L.low.balance L.high L.valid true false (by decide) (by decide)
  rw [L.low.edge_growth L.high L.valid false true (by decide),
    L.low.edge_growth L.high L.valid true false (by decide),
    L.low.even_growth L.high L.valid] at he
  have hi := step_middle L.aα L.αi₀ L.i₀b
  have hu := step_right L.ab L.bu (L.ui.trans L.iβ)
  have hv := step_right L.ab L.bv L.vs
  have hk := step_right L.ab (L.bv.trans (L.vk.trans L.kk₀)) L.k₀h
  have hn := step_right L.ab (L.bv.trans (L.vγ.trans L.γn₀)) (L.n₀n.trans L.nl)
  have hj := step_right L.ab (L.bv.trans (L.vγ.trans L.γj)) L.jζ
  have ho := step_neg L.ab (L.bc.trans (L.co.trans L.oo₀))
  linarith! only [he,hi,hu,hv,hk,hn,hj,ho]

theorem gap_log :
    step L.a L.b L.u + step L.a L.b L.v < step L.a L.b L.c := by
  have he := L.first_log
  rw [L.low.odd_growth L.high L.valid] at he
  have hr := step_left L.ab L.rp L.ra
  have hd := step_right L.ab (L.bv.trans L.vd) L.dγ
  linarith! only [he,hr,hd]

theorem early_log :
    2 * (step L.a L.b L.u + step L.a L.b L.v) + step L.a L.b L.r +
      step L.a L.b L.γ + step L.a L.b L.j < growth L.a L.b L.Q + step L.a L.b L.c := by
  have hp : 0 < L.W.eval L.a := L.valid.pos true _ L.low.pos
  have hq : 0 < L.W.eval L.b := L.valid.pos true _ L.high.pos
  have hn : 0 ≤ growth L.a L.b L.W :=
    change_nonneg hp (L.valid.width_mono true L.low.pos L.ab.le)
  have he : growth L.a L.b L.Q =
      step L.a L.b 0 + growth L.a L.b (L.D.P true) + growth L.a L.b L.W := by
    rw [growth,L.at_one L.low,L.at_one L.high,step,sub_zero,sub_zero,
      change_mul (mul_pos L.low.pos (L.low.sign true)).ne'
        (mul_pos L.high.pos (L.high.sign true)).ne' hp.ne' hq.ne',
      change_mul L.low.pos.ne' L.high.pos.ne' (L.low.sign true).ne (L.high.sign true).ne]
    rfl
  linarith only [L.first_log,L.gap_log,hn,he]


theorem small : (L.u-L.c)*(L.v-L.c) < (L.c-L.a)*(L.c-L.b) := by
  have ha := sub_pos.mpr L.ac
  have hb := sub_pos.mpr L.bc
  have ua := sub_pos.mpr (L.ab.trans L.bu)
  have ub := sub_pos.mpr L.bu
  have va := sub_pos.mpr (L.ab.trans L.bv)
  have vb := sub_pos.mpr L.bv
  have he := L.gap_log
  rw [step,step,step,← neg_sub L.u L.a,← neg_sub L.u L.b,← neg_sub L.v L.a,
    ← neg_sub L.v L.b,← neg_sub L.c L.a,← neg_sub L.c L.b,change_neg,change_neg,
    change_neg] at he
  unfold changeLog at he
  have hh : (L.u-L.b)*(L.v-L.b)*(L.c-L.a) < (L.u-L.a)*(L.v-L.a)*(L.c-L.b) := by
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos ub vb) ha) (mul_pos (mul_pos ua va) hb),
      Real.log_mul (mul_pos ub vb).ne' ha.ne',Real.log_mul ub.ne' vb.ne',
      Real.log_mul (mul_pos ua va).ne' hb.ne',Real.log_mul ua.ne' va.ne']
    linarith only [he]
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr L.ab)).mp
  linarith only [hh]

end
end SPR.N9.Short.Layout




