import SPR.N9.Origin.Layout

/-!
# Comparison with the unshifted lower even term on the last pair
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Bands Ratio Shift

namespace Block

variable (B : Block)

theorem late_val {up : Bool} (p : Pin B.D 5 up) :
    B.S.eval p.t = -((B.D.P false).eval p.t) * B.W.eval p.t := by
  have h := p.zero true false (by decide) (by decide)
  simp only [S,W,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at h ⊢
  linarith only [h]

theorem late_pos {up : Bool} (p : Pin B.D 5 up) : 0 < B.S.eval p.t := by
  rw [B.late_val p]
  exact mul_pos (neg_pos.mpr (p.sign false)) (B.valid.pos false _ p.pos)

theorem fourth (k : Bool) {t : ℝ} (h₂ : B.D.z false k 2 < t)
    (h₃ : t < B.D.z false k 3) : (B.D.A false k).eval t < 0 := by
  have h₀ := (B.valid.upper false k (by decide : (0 : Fin 4) < 2)).trans h₂
  have h₁ := (B.valid.upper false k (by decide : (1 : Fin 4) < 2)).trans h₂
  rw [B.valid.edge_eval]
  exact mul_neg_of_pos_of_neg (B.valid.top _ _) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁)) (sub_pos.mpr h₂))
    (sub_neg.mpr h₃))

theorem hx : B.H.eval B.x < 0 :=
  B.fourth false (B.raw.βv.trans B.raw.vx) (B.raw.xy.trans B.raw.yN)

theorem hy : B.H.eval B.y < 0 :=
  B.fourth false (B.raw.βv.trans (B.raw.vx.trans B.raw.xy)) B.raw.yN

theorem gap :
    growth B.x B.y B.S < growth B.x B.y (B.D.P false) + growth B.x B.y B.H := by
  have ha : 0 < B.H'.eval B.x :=
    B.valid.third false true (B.ξ'i.trans (B.raw.iv.trans B.raw.vx)) B.xβ'
  have hb : B.H'.eval B.y < 0 :=
    B.fourth true (B.β'k.trans B.raw.ky) (B.raw.yh.trans B.hN')
  have hp : 0 < B.W.eval B.x := B.valid.pos false _ B.late.pos
  have hq : 0 < B.W.eval B.y := B.valid.pos false _ B.last.pos
  have ex : -B.H.eval B.x < B.W.eval B.x := by
    rw [W,Data.W,eval_sub,sub_eq_add_neg]
    exact lt_add_of_pos_left _ ha
  have ey : B.W.eval B.y < -B.H.eval B.y := by
    rw [W,Data.W,eval_sub,sub_eq_add_neg]
    exact add_lt_of_neg_left _ hb
  have h₁ := change_lt hp hq (neg_pos.mpr B.hx) (neg_pos.mpr B.hy)
    ((mul_lt_mul_of_pos_right ey (neg_pos.mpr B.hx)).trans
      (mul_lt_mul_of_pos_left ex (neg_pos.mpr B.hy)))
  rw [change_neg] at h₁
  unfold growth
  rw [B.late_val B.late,B.late_val B.last,
    change_mul (neg_ne_zero.mpr (B.late.sign false).ne)
      (neg_ne_zero.mpr (B.last.sign false).ne) hp.ne' hq.ne',change_neg]
  exact add_lt_add_right h₁ _

theorem final_bound :
    growth B.x B.y B.S < step B.x B.y B.r + step B.x B.y B.s + step B.x B.y B.ξ +
      2 * step B.x B.y B.v + step B.x B.y B.l + step B.x B.y B.N + step B.x B.y B.n := by
  have he := B.late.balance B.last B.valid true false (by decide) (by decide)
  rw [B.late.edge_growth B.last B.valid false true (by decide),
    B.late.edge_growth B.last B.valid true false (by decide),
    B.late.odd_growth B.last B.valid] at he
  have hg : growth B.x B.y B.H = step B.x B.y B.ε + step B.x B.y B.ξ +
      step B.x B.y B.β + step B.x B.y B.N := by
    exact four_growth (B.valid.upper false false (by decide : (0 : Fin 4) < 1))
      (B.valid.upper false false (by decide : (1 : Fin 4) < 2))
      (B.valid.upper false false (by decide : (2 : Fin 4) < 3))
      (B.valid.deg false false) (B.valid.root _ _ _) (B.valid.root _ _ _)
      (B.valid.root _ _ _) (B.valid.root _ _ _) B.hx.ne B.hy.ne
  have h₁ := step_left B.raw.xy (B.αα'.trans B.α'ξ')
    (B.ξ'i.trans (B.raw.iv.trans B.raw.vx))
  have h₂ := step_middle B.xβ' B.β'k B.raw.ky
  have h₃ := step_right B.raw.xy B.raw.yh B.hN'
  have h₄ := step_left B.raw.xy B.ee' (B.e'r.trans (B.raw.rs.trans B.raw.sx))
  have h₅ := step_left B.raw.xy B.raw.iv B.raw.vx
  have h₆ := step_left B.raw.xy B.raw.βv B.raw.vx
  linarith! only [he,hg,h₁,h₂,h₃,h₄,h₅,h₆,B.gap]

end Block

end
end SPR.N9.Origin

