import SPR.N9.Interval.Layout
import SPR.N9.Interval.Envelope

/-!
# The four-factor price paid by the same two physical rows
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial Bands Ratio Shift Origin
open SPR.N8.Twin (Pair)

namespace Source

variable (B : Source)

theorem early_zero {up : Bool} (p : Pin B.D 3 up) :
    B.Q.eval p.t + B.P.eval p.t * B.E.eval p.t = 0 := by
  have h := p.zero false true (by decide) (by decide)
  simp only [Q,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at h ⊢
  linarith only [h]

theorem early_min :
    growth B.a B.b B.P ≤ growth B.a B.b B.Q := by
  have ha := B.valid.pos true _ B.low.pos
  have hb := B.valid.pos true _ B.high.pos
  have ht := change_nonneg ha (B.valid.width_mono true B.low.pos B.ab.le)
  unfold growth
  rw [eq_neg_of_add_eq_zero_left (B.early_zero B.low),
    eq_neg_of_add_eq_zero_left (B.early_zero B.high),change_neg,
    change_mul (B.low.sign true).ne (B.high.sign true).ne ha.ne' hb.ne']
  exact le_add_of_nonneg_right ht

theorem chord :
    step B.layout.a B.layout.b 0 + step B.layout.a B.layout.b B.layout.u+
      2 * step B.layout.a B.layout.b B.layout.v <
        growth B.layout.a B.layout.b (taylor B.ε B.Q) := by
  have he := B.low.balance B.high B.valid false true (by decide) (by decide)
  rw [B.low.edge_growth B.high B.valid false false (by decide),
    B.low.edge_growth B.high B.valid true true (by decide),B.low.even_growth B.high B.valid] at he
  have hu := B.bc.trans B.cu
  have hv := hu.trans B.uv
  have hg := B.vs.trans (B.sd.trans (B.dh.trans (B.hw.trans B.wγ)))
  have h₁ := step_left B.ab B.li B.ia
  have h₂ := step_middle B.aα B.αm B.mb
  have h₃ := step_right B.ab (hv.trans B.vn) B.nh
  have h₄ := step_neg B.ab (hv.trans (hg.trans B.γo))
  have h₅ := step_right B.ab hu (B.ue.trans B.eβ)
  have h₆ := step_right B.ab hv B.vs
  have h₇ := step_right B.ab hv hg
  simp only [layout,moved_growth,moved_zero,moved_step]
  linarith! only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,B.early_min]

end Source

section
variable {a b u v : ℝ} {L M : Pair} {q : ℝ[X]}

private theorem expand_log (h : 0 < q.coeff 8)
    (he : ∀ t, q.eval t = q.coeff 8 * L.val t * M.val t * (v - t) ^ 2 * (u - t) ^ 2)
    (ha : a < b) (hb : b < u) (hu : u < v) (hl : 0 < L.val a) (hl' : 0 < L.val b)
    (hm : 0 < M.val a) (hm' : 0 < M.val b) :
    growth a b q = changeLog (L.val a * M.val a) (L.val b * M.val b)+
      2 * step a b u + 2 * step a b v := by
  have aux {t : ℝ} (ht : t < u) (x : 0 < L.val t) (y : 0 < M.val t) :
      Real.log (q.eval t) = Real.log (q.coeff 8) + Real.log (L.val t * M.val t)+
        2 * Real.log (t - v) + 2 * Real.log (t - u) := by
    have hz := sub_pos.mpr (ht.trans hu)
    have hs := sub_pos.mpr ht
    rw [he, mul_assoc (q.coeff 8) (L.val t),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul h.ne' (mul_pos x y).ne',
      Real.log_pow,Real.log_pow,← neg_sub t v,← neg_sub t u,Real.log_neg_eq_log,Real.log_neg_eq_log]
    norm_num
  rw [growth,changeLog,aux hb hl' hm',aux (ha.trans hb) hl hm]
  unfold step changeLog
  ring

theorem price (hp : 0 < a) (ha : a < b) (hb : b < u) (hu : u < v)
    (h : 0 < q.coeff 8)
    (he : ∀ t, q.eval t = q.coeff 8 * L.val t * M.val t * (v - t) ^ 2 * (u - t) ^ 2)
    (hl : 0 < L.val a) (hl' : 0 < L.val b) (hm : 0 < M.val a) (hm' : 0 < M.val b)
    (hc : step a b 0 + step a b u + 2 * step a b v < growth a b q) :
    b * (b + (u - b)) * (L.val a * M.val a) ≤ a * (a + (u - b)) * (L.val b * M.val b) := by
  rw [expand_log h he ha hb hu hl hl' hm hm'] at hc
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr (ha.trans hb)
  have h₃ := hp.trans ha
  have ht : changeLog (a * (u - b)) (b * (u - a)) <
      changeLog (L.val a * M.val a) (L.val b * M.val b) := by
    rw [change_mul hp.ne' h₃.ne' h₁.ne' h₂.ne']
    unfold step changeLog at *
    rw [sub_zero,sub_zero,← neg_sub u a,← neg_sub u b,Real.log_neg_eq_log,Real.log_neg_eq_log] at hc
    linarith only [hc]
  have hh : b * (u - a) * (L.val a * M.val a) < a * (u - b) * (L.val b * M.val b) := by
    by_contra! hn
    have hz := Real.log_le_log (by positivity) hn
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (y := L.val a * M.val a)
      (by positivity) (by positivity)] at hz
    unfold changeLog at ht
    linarith only [hz,ht]
  apply le_of_mul_le_mul_left _ h₁
  linarith only [mul_lt_mul_of_pos_left hh (show 0 < a + (u - b) by positivity),
    mul_pos (mul_pos (mul_pos h₃ hp) (sub_pos.mpr ha)) (mul_pos hl hm)]

end
end
end SPR.N9.Interval

