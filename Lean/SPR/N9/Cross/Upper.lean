import SPR.N9.Cross.Order
import SPR.N9.Opposed.Square
import SPR.N9.Normal.Chords

/-!
# The saturated upper corner and the two exact lower readings
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open Relay

private theorem rise : 0 < L.K.coeff 9 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (L.ok.deg false) (L.ok.edge false true))
  rw [K,Normal.Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4 + 4 < 9)),
    zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (L.ok.deg true)
      (L.ok.edge true true)]
  exact mul_pos (L.ok.lead _) (L.ok.top _ _)

abbrev Pole (g : ℝ) := Opposed.Layout.Form L.K L.a L.b L.m L.p g

theorem k_form : ∃ g, L.Pole g := by
  obtain ⟨q,he,hq,ht⟩ := regular (L.ok.sheet true true) L.low.pos L.ab
    (L.bu.trans (L.uv.trans L.vm)) L.mp (L.low.zero true true (by decide) (by decide))
    (L.high.zero true true (by decide) (by decide))
    (L.late.zero true true (by decide) (by decide))
    (L.late₂.zero true true (by decide) (by decide))
  have hp : 0 < (L.D.Q true true).eval 0 := by
    simp only [Normal.Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
    exact mul_pos (L.ok.start _) (L.ok.initial _ _)
  rw [he,eval_mul,eval_pow,← coeff_zero_eq_eval_zero] at hp
  have hi := pos_of_mul_pos_right hp (sq_nonneg _)
  have hj := L.rise
  refine ⟨q.coeff 0 / (L.D.Q true true).coeff 9,hj,div_pos (by rwa [coeff_zero_eq_eval_zero]) hj,?_⟩
  unfold K at hj ⊢
  conv => lhs; rw [he,eq_X_add_C_of_natDegree_le_one hq,←ht]
  rw [mul_add (C ((L.D.Q true true).coeff 9)),←map_mul,mul_div_cancel₀ _ hj.ne']

theorem Qzero : L.Q.eval L.u = 0 := L.early.zero false true (by decide) (by decide)
theorem Qend : L.Q.eval L.v = 0 := L.early₂.zero false true (by decide) (by decide)

theorem KQ : L.K = L.Q + L.P * L.E := by
  simp only [K,Q,E,P,Normal.Data.Q,Normal.Data.W]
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


end Frame

end
end SPR.N9.Cross

