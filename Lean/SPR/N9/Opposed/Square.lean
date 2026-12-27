import SPR.N9.Opposed.Order
import SPR.N9.Relay.Fit

/-!
# The negative real root of each saturated polynomial
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


open Relay

private theorem rise (u v : Bool) : 0 < (L.D.Q u v).coeff 9 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (L.ok.deg false) (L.ok.edge false u))
  rw [Normal.Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4+4 < 9)),
    zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (L.ok.deg true)
      (L.ok.edge true v)]
  exact mul_pos (L.ok.lead _) (L.ok.top _ _)

structure Form (P : ℝ[X]) (a b c d g : ℝ) : Prop where
  lead : 0 < P.coeff 9
  pos : 0 < g
  identity : P = quad a b c d ^ 2 * (C (P.coeff 9) * (X + C g))

private theorem factor (u v : Bool) {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d)
    (ha' : (L.D.Q u v).eval a = 0) (hb' : (L.D.Q u v).eval b = 0)
    (hc' : (L.D.Q u v).eval c = 0) (hd' : (L.D.Q u v).eval d = 0) :
    ∃ g, Form (L.D.Q u v) a b c d g := by
  obtain ⟨q,he,hq,ht⟩ := regular (L.ok.sheet u v) ha hab hbc hcd ha' hb' hc' hd'
  have hp : 0 < (L.D.Q u v).eval 0 := by
    simp only [Normal.Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
    exact mul_pos (L.ok.start _) (L.ok.initial _ _)
  rw [he,eval_mul,eval_pow,← coeff_zero_eq_eval_zero] at hp
  have hi := pos_of_mul_pos_right hp (sq_nonneg _)
  have hj := L.rise u v
  refine ⟨q.coeff 0 / (L.D.Q u v).coeff 9,hj,div_pos (by rwa [coeff_zero_eq_eval_zero]) hj,?_⟩
  conv => lhs; rw [he,eq_X_add_C_of_natDegree_le_one hq,←ht]
  rw [mul_add (C ((L.D.Q u v).coeff 9)),←map_mul,mul_div_cancel₀ _ hj.ne']

theorem s_form : ∃ g, Form L.S L.τ L.x L.y L.w g :=
  L.factor false false L.τpos (L.τu.trans (L.uv.trans L.vx)) L.xy
    (L.ym.trans (L.mp.trans L.pw))
    (L.first.zero false false (by decide) (by decide))
    (L.mid.zero false false (by decide) (by decide))
    (L.mid₂.zero false false (by decide) (by decide))
    (L.last.zero false false (by decide) (by decide))

theorem k_form : ∃ g, Form L.K L.a L.b L.m L.p g :=
  L.factor true true L.low.pos L.ab (L.bu.trans (L.uv.trans L.vm)) L.mp
    (L.low.zero true true (by decide) (by decide))
    (L.high.zero true true (by decide) (by decide))
    (L.late.zero true true (by decide) (by decide))
    (L.late₂.zero true true (by decide) (by decide))

end Layout

end
end SPR.N9.Opposed

