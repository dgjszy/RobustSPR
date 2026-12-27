import SPR.N9.Opposed.Square

/-!
# The three actual even readings and a strict chord comparison
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


theorem Qzero : L.Q.eval L.u = 0 := L.early.zero false true (by decide) (by decide)
theorem Qend : L.Q.eval L.v = 0 := L.early₂.zero false true (by decide) (by decide)

theorem KQ : L.K = L.Q + L.P * L.E := by
  simp only [K,Q,E,P,Normal.Data.Q,Normal.Data.W]
  ring

theorem QS : L.Q = L.S + X * L.T * L.D₁ := by
  simp only [Q,S,T,D₁,Normal.Data.Q,Normal.Data.W]
  ring

theorem K_growth : growth L.u L.v L.K = growth L.u L.v L.P + growth L.u L.v L.E := by
  rw [← growth_mul (L.early.sign false).ne (L.early₂.sign false).ne
    (L.ok.pos false _ L.upos).ne' (L.ok.pos false _ L.vpos).ne']
  unfold growth
  rw [L.KQ,eval_add,eval_add,L.Qzero,L.Qend,zero_add,zero_add]

theorem front : L.F₁.eval L.u < L.E.eval L.u := by
  have h := L.ok.second false false L.fu L.ui
  rw [E,Normal.Data.W,eval_sub]
  linarith only [h]

theorem F₁_pos : 0 < L.F₁.eval L.u := L.ok.third false true L.πu (L.uv.trans L.vγ)

theorem across : L.E.eval L.v < L.F₁.eval L.x := by
  have hm := L.ok.width_mono false L.vpos L.vx.le
  have hx := L.ok.third false false L.ix L.xk
  exact hm.trans_lt (by rw [Normal.Data.W,eval_sub]; exact sub_lt_self _ hx)

theorem second : L.E.eval L.v < L.F₁.eval L.v := by
  have hv := L.ok.third false false (L.iβ.trans L.βv) L.vk
  rw [E,Normal.Data.W,eval_sub]
  exact sub_lt_self _ hv

theorem chord {t : ℝ} (h : L.E.eval L.v < L.F₁.eval t) :
    growth L.u L.v L.E < growth L.u t L.F₁ :=
  sub_lt_sub (Real.log_lt_log (L.ok.pos false _ L.vpos) h)
    (Real.log_lt_log L.F₁_pos L.front)

theorem first_bound : growth L.u L.v L.E < growth L.u L.v L.F₁ :=
  L.chord L.second

theorem next_bound : growth L.u L.v L.E <
    growth L.u L.v L.F₁ + 2 * (step L.v L.x L.u + step L.v L.x L.p) := by
  have hx := L.chord L.across
  rw [show growth L.u L.x L.F₁ = growth L.u L.v L.F₁ + growth L.v L.x L.F₁ by
    unfold growth changeLog; ring] at hx
  refine hx.trans (add_lt_add_right ?_ _)
  rw [factor_growth (L.ok.z_order false true).injective (L.ok.edge false true)
    (L.ok.root false true) ((L.ok.pos false _ L.vpos).trans L.second).ne'
    ((L.ok.pos false _ L.vpos).trans L.across).ne',Fin.sum_univ_four]
  change step L.v L.x L.ρ + step L.v L.x L.π + step L.v L.x L.γ + step L.v L.x L.δ < _
  linarith only [step_left L.vx L.ρu L.uv,step_left L.vx L.πu L.uv,
    step_right L.vx L.xγ (L.γj.trans (L.jm.trans L.mp)),
    step_right L.vx (L.xN.trans L.Nδ) L.δp]

end Layout

end
end SPR.N9.Opposed

