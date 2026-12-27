import SPR.N9.Recover115.Exact

/-!
# Every actual pair of terminal contacts passes the full scalar test
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Recover115
variable {D : Frame} (F : D.Fifth)

theorem qb {p q : ℝ} (hj : D.j < p) (hq : p < q) : D.β < q :=
  D.βh.trans (D.hm.trans (D.mj.trans (hj.trans hq)))

theorem leftFee_pos {p q : ℝ} (h : D.Live) (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    0 < F.leftFee p q := by
  have hm := F.taken_pos h
  have hd := F.draw_pos hn hj hq
  have ht := sub_pos.mpr (qb hj hq)
  have ha := sub_pos.mpr (F.iu.trans F.uv)
  have hb := sub_pos.mpr D.βk
  have hc := sub_pos.mpr F.tv
  have hw := sub_pos.mpr F.vb
  unfold leftFee Recover115.debit left
  positivity

theorem rightFee_pos {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    0 < F.rightFee p q := by
  have hd := F.draw_pos hn hj hq
  have ht := sub_pos.mpr (qb hj hq)
  have ha := sub_pos.mpr (F.iu.trans F.uv)
  have hb := sub_pos.mpr D.βk
  have hw := sub_pos.mpr F.vb
  unfold rightFee right
  positivity

theorem exact_test {p q : ℝ} (h : D.Live) (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    F.allows p q := by
  apply (criterion (m := F.constantFee p q) (sub_pos.mpr F.vb) (F.leftFee_pos h hn hj hq)
    (F.rightFee_pos hn hj hq) (F.draw_pos hn hj hq)).mp
  refine ⟨D.β-D.x,sub_pos.mpr D.xβ,sub_lt_sub_left F.vx _,?_⟩
  rw [show D.β-F.v-(D.β-D.x) = D.x-F.v by ring,← F.paid_split]
  exact lt_sub_iff_add_lt'.mp (F.portion h hn hj hq hs)

end
end SPR.N9.Twelve.Frame.Fifth
